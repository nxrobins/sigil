import WorkerLease.Claim

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Fixed reader ids in the signed differential harness. Attempt 0 is
    suspended. Attempts 1 and 2 force an intervening durable failure
    and a retry, or a second guard awaiting its load. -/
def entry (i : Nat) : List Op := [.upgrade i,.first i,.lock i,.second i]
def fault : List Op :=
  entry 1 ++ [.probe 1 false,.leave 1] ++ entry 2 ++ [.probe 2 true,.leave 2]

structure Cut where
  name : String
  prior : List Op
  later : List Op
  supplied : Bool := false
  other : Bool := false

def cuts : List Cut :=
  let guard : List Op := [.upgrade 0,.first 0,.lock 0]
  let inside := entry 0
  let busy := inside ++ [.probe 0 true]
  let judged := busy ++ [.probe 0 true]
  let finish : List Op := [.probe 0 true,.leave 0]
  [⟨"taken",[.upgrade 0],[.first 0,.lock 0,.second 0,.probe 0 true,.probe 0 true,.leave 0],false,false⟩,
   ⟨"upgraded",[.upgrade 0],[.first 0],true,false⟩,
   ⟨"queued",[.upgrade 0,.first 0],[.lock 0,.second 0],true,false⟩,
   ⟨"guarded",guard,[.second 0],false,false⟩,
   ⟨"entered",inside,.probe 0 true :: finish,false,false⟩,
   ⟨"dispatched",busy,finish,false,false⟩,
   ⟨"checked",judged,[.leave 0],false,false⟩,
   ⟨"latched",busy ++ fault,finish,false,false⟩,
   ⟨"later",judged ++ fault,[.leave 0],false,false⟩,
   ⟨"pair",busy ++ [.upgrade 1,.first 1,.lock 1],.second 1 :: finish,false,true⟩]

def Cut.ops (cut : Cut) : List Op :=
  let refuse : List Op := [.upgrade 3,.first 3]
  let clear : List Op := [.clear]
  let wait := cut.prior ++ [.take]
  if cut.name = "taken" then wait ++ cut.later ++ [.retire,.clear]
  else wait ++ [.retire] ++ refuse ++
    (if cut.supplied then clear ++ cut.later else cut.later ++ clear)

/-- Record the actual flag and both lease samples at their respective
    transition points. Later changes to failed never rewrite a sample. -/
structure Report where
  lockBusy : Bool := false
  admitted : Bool := false
  passed : List Bool := []
  second : Bool := false
  late : Bool := false

def Report.record (r : Report) (s : Slot) : Op → Report
  | .retire => {r with lockBusy := !(s.readers.isEmpty && s.guards.isEmpty)}
  | .second 0 => {r with admitted := accepting s.mode}
  | .second 1 => {r with second := accepting s.mode}
  | .first 3 => {r with late := accepting s.mode}
  | .probe 0 ok => {r with passed := r.passed ++ [!s.failed && ok]}
  | _ => r

def scan : Slot → Report → List Op → Option (Slot × Report)
  | s,r,[] => some (s,r)
  | s,r,x::xs => (tick s x).bind fun t => scan t (r.record s x) xs

theorem scans (s : Slot) (r : Report) (xs : List Op) :
    (scan s r xs).map Prod.fst = replay s xs := by
  induction xs generalizing s r with
  | nil => rfl
  | cons x xs ih =>
    simp only [replay,scan]
    cases tick s x with
    | none => rfl
    | some t => exact ih t _

def outcomeFlags (r : Report) : Conditions :=
  {reader := r.admitted, initialLease := r.passed[0]?.getD false, finalLease := r.passed[1]?.getD false}

def sigilCall (d : Endpoint) (route : Route) : Call :=
  let presented := match route with
    | .forge | .serve _ => none
    | .mcp | .library => some d.frozen.text
  ⟨route,presented,#[255,10,0],4097⟩

def visible (answer : Admission.Decision) : String :=
  match answer with
  | .returned a =>
    let hex := a.bytes.toList.map fun b =>
      ("0123456789abcdef".toList[b.toNat / 16]?.getD '?').toString ++
      ("0123456789abcdef".toList[b.toNat % 16]?.getD '?').toString
    String.join hex ++ "-" ++ toString a.charge
  | .refused .assumptions => "assumptions_unmet"
  | .refused .rejected => "rejected"
  | .refused _ => "unexpected"

/-- Keep the caller route and the real output and cost specification.
    The exchange in this comparison is the successful child observation.
    Full worker transport obligations are checked separately. -/
def result (d : Endpoint) (c : Call) (e : Conditions) : String :=
  visible (Admission.run d c [] e (.frame (some d.held) (some (expectedReply d.frozen c)))).decision

def replayCuts (label : String) (one two : Endpoint) : IO Unit := do
  for (name,route) in [("forge",Route.forge),("mcp",.mcp),("serve",.serve 4097),("library",.library)] do
    let c := sigilCall one route
    for cut in cuts do
      let some (slot,r) := scan {} {} cut.ops | throw (IO.userError ("blocked " ++ cut.name))
      unless slot.mode == .cleared && slot.readers.isEmpty && slot.guards.isEmpty &&
        slot.strong.isEmpty && slot.queued.isEmpty &&
        r.passed.length == (if r.admitted then 2 else 0) do
        throw (IO.userError "incomplete retirement")
      let busy := if r.lockBusy then "1" else "0"
      let late := if cut.name == "taken" then "-" else result one c {reader := r.late}
      let old := result one c (outcomeFlags r)
      let other := if cut.other then result one c {reader := r.second} else "-"
      let next := if cut.supplied then result two (sigilCall two route) {} else "-"
      IO.println s!"Lease {label} {name} {cut.name} {busy} {late} {old} {other} {next}"

end WorkerLease
