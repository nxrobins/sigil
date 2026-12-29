import Functional.Wasm.Relational

open Functional Functional.Wasm

/- Distinguish validation rules that coincide on the three pilot programs.
   The examples exercise the rule definitions outside the accepted images.
   They do not add instructions or types to the pilot. -/
namespace ValidationControls
open Spec Spec.Validation Kind

private def vacant : Locals := [.uninitialized i32]
private def initialized : Locals := [.initialized i32]

example (j : Judgement) : ¬Single pilot vacant [] [i64] (.get 0) j := by
  intro h
  cases h with
  | numeric h => contradiction
  | read h => simp [vacant] at h

example : Single pilot vacant [] [i64] (.set 0) ⟨[i32],[0],[]⟩ :=
  .write (l := .uninitialized i32) rfl

example : ¬Sub vacant ⟨[],[],[]⟩ ⟨[],[0],[]⟩ := by
  intro h
  have z := h.already 0 (by simp [difference_mem])
  simp [vacant] at z

example : Sub initialized ⟨[],[],[]⟩ ⟨[],[0],[]⟩ := by
  refine ⟨rfl,rfl,?_⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp (difference_mem.mp hx).1
  exact ⟨i32,rfl⟩

example : ¬InScope initialized ⟨[],[1],[]⟩ := by simp [InScope,initialized]
example : difference [3,1,1,2,3,4] [2,3] = [1,1,4] := rfl

example (a b : List Kind) :
    blockLabel a b = b ∧ loopLabel a b = a ∧
    condLabel_1 a b = b ∧ condLabel_2 a b = b ∧
    block a b = ⟨a,[],b⟩ ∧ loop a b = ⟨a,[],b⟩ ∧
    Validation.cond a b = ⟨a ++ [i32],[],b⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example (address result : Kind) : load address result = ⟨[address],[],[result]⟩ := rfl

example : memarg 0 (2^32-1) 8 32 ∧ ¬memarg 0 (2^32) 8 32 ∧
    ¬memarg 1 0 8 32 := by unfold memarg; decide

end ValidationControls

namespace LinkingControls
open Spec Spec.Linking

-- The profile happens to use index 8 in both the type and function
-- spaces. Repeated and disordered indices distinguish the lookups.
example : functionAt {pilot with
    imports := [("m","a",3),("m","b",2),("m","c",3)]} 1 = pilot.types[2]? := rfl
example : declared {pilot with functions := [3,0,3]} = [3,0,3,8] := rfl
example : declared pilot = [8,8] := rfl
example : expand ⟨[entryType],1⟩ = none := rfl
example : typedHost [("m","f",0)] [] = none := rfl
example : typedHost [] [.func (roll entryType)] = none := rfl
example : typedHost [("m","f",0)] [.global] = none := rfl
example : typedHost [("m","f",0)] [.func ⟨[entryType],1⟩] = none := rfl
example : exportType interface.outputs "tool_main" = none := rfl
example : exportType interface.outputs "tool__tool_main" =
    some (.func (roll entryType)) := rfl

private def undeclared : Env
  | .funcs => [.function (roll entryType)]
  | _ => []

example (ty : Linking.Ty) : ¬Constant undeclared (.function 0) ty := by
  intro h
  cases h with
  | function _ member => simp [undeclared,refMembers] at member

example : ¬Sub (.ref true .func) (.ref false .func) := by
  intro h
  cases h

example (b : Body) : ¬Judged pilot b ⟨interface.inputs,expectedExports.reverse⟩ := by
  intro h
  have eq := congrArg (fun m => m.outputs.map Prod.fst) (pilot_interface h)
  exact absurd eq (by decide +kernel)

example (b : Body) : ¬Judged {pilot with exports := [("x",.mem 0),("x",.global 0)]}
    b interface := by
  rintro ⟨_,_,p,_⟩
  have h := p.disjoint
  simp at h

end LinkingControls

namespace StoreControls
open Spec Spec.Instantiation

-- Exercise unequal indices, addresses and lengths, including the zero
-- case at the exact end and at one past it. ELEM.DROP must use the
-- source address, and no references may survive a successful drop.
private def moved : Instantiation.Instance :=
  {owner with
    funcs := [2,1,4], globals := [5,6], mems := [7,8],
    tables := [0,1], elems := [1,0]}
private def movedStore : Instantiation.Store :=
  {boot with
    tables := [⟨1,[none]⟩,⟨4,[none,none,none,some 3]⟩],
    elems := [[4],[2,1]]}

example : remap moved (.func 1) = some (.func 1) := rfl
example : remap moved (.global 1) = some (.global 6) := rfl
example : remap moved (.mem 1) = some (.mem 8) := rfl
example : remap moved (.func 3) = none := rfl
example : supplied boot [8] = none := rfl
example : runOps moved movedStore [] (segment 0 1 1 2) =
    some {movedStore with
      tables := [⟨1,[none]⟩,⟨4,[none,some 2,some 1,some 3]⟩]
      elems := [[4],[]]} := rfl
example : runOps moved movedStore [] (segment 0 0 0 2) = none := rfl
example : runOps moved movedStore [] (segment 1 1 1 2) = none := rfl
example : runOps moved movedStore [] (segment 0 2 0 0) = none := rfl
example : runOps moved movedStore [] [.drop 2] = none := rfl
example : runOps moved movedStore [1,0] [.init 0 0] = none := rfl
example : runOps moved movedStore [] (.drop 0 :: segment 0 1 0 1) = none := rfl
example : transfer [4,1] 1 1 [none,none] 1 = some [none,some 1] := rfl
example : transfer [4] 1 1 [none] 0 = some [none] := rfl
example : transfer [4] 2 1 [none] 0 = none := rfl
example : transfer [4] 1 2 [none] 0 = none := rfl
example (fn : Body) : callGuest (ready fn) 8 [.i32 0,.i64 0] 0 = none := rfl
example (fn : Body) : callGuest (ready fn) 8 [.i64 0] 0 = none := rfl
example (fn : Body) : callGuest (ready fn) 0 [.i32 1] 0 = none := rfl
example (fn : Body) : instantiate {pilot with functions := [9]} fn = none := rfl
example (fn : Body) : instantiate {pilot with offset := 1} fn = none := rfl
example (fn : Body) : launch pilot fn "tool_main" #[] 1 = none := rfl
example (fn : Body) : launch pilot fn "tool__tool_main" #[] (2^64) = none := rfl
example (fn : Body) : stage (ready fn) 0 2 #[] = none := rfl
example (fn : Body) :
    stage {ready fn with globals := [0,65536]} 0 1 #[10] = none := rfl

end StoreControls

namespace ContextControls
open Spec Spec.Context

private def world := Instantiation.staged echoBody #[]
private def k : Code := .op (.const64 42) .stop
private def bottom : Scope := ⟨0,some k,.stop⟩
private def top : Scope := ⟨0,none,k⟩

-- Distinguish a branch continuation from a label's outer suffix.
example : inspect world [] 2 [] (.label bottom (.plain [] (.op (.br 0) k))) =
    .step (.plain [] (.loop k .stop)) [] 2 [] := rfl
example : inspect world [] 2 [] (.label bottom (.plain [] .stop)) =
    .step (.plain [] .stop) [] 2 [] := rfl
example : inspect world [] 2 [] (.label top (.plain [] (.op (.br 2) .stop))) =
    .step (.plain [] (.op (.br 1) k)) [] 2 [] := rfl
example : inspect world [] 2 [] (.label top (.plain [.i64 3] (.op .ret .stop))) =
    .step (.plain [.i64 3] (.op .ret k)) [] 2 [] := rfl
example : pack [] (.op (.const32 7) k) = .plain [.i64 42,.i32 7] .stop := rfl
example : inspect world [] 1 [] (.plain [.i32 3] (.cond k .stop .stop)) =
    .step (.plain [] (.block k .stop)) [] 1 [] := rfl
example : inspect world [] 0 [] (.trap [.i32 1] .stop) = .step (.trap [] .stop) [] 0 [] := rfl
example : inspect world [] 0 [] (.trap [] k) = .step (.trap [] .stop) [] 0 [] := rfl
example : inspect world [] 0 [] (.trap [] .stop) = .abort := rfl
example : inspect world [] 0 [] (.label top (.trap [] .stop)) =
    .step (.trap [] k) [] 0 [] := rfl

-- A rejected debit leaves its own continuation in place until trap-instrs.
-- The enclosing label's suffix also needs a separate discard.
private def request : Machine :=
  inside [top,outer] (.reference 0 fuelType [.i32 1,.i64 9] k) [] 0 []
example : run world request 1 = inside [top,outer] (.trap [.i64 9] k) [] 0 [] := rfl
example : run world request 2 = inside [top,outer] (.trap [] .stop) [] 0 [] := rfl
example : run world request 3 = inside [outer] (.trap [] k) [] 0 [] := rfl
example : run world request 4 = inside [outer] (.trap [] .stop) [] 0 [] := rfl
example : run world request 5 = inside [] (.trap [] .stop) [] 0 [] := rfl
example : run world request 6 = ⟨.done .exhausted,0,[]⟩ := rfl
example : tick world {request with credit := 1} =
    inside [top,outer] (.plain [.i64 42,.i64 9] .stop) [] 0 [.debit] := rfl
example : response world 1 [.i32 1] k [] 1 [] = .unsupported := rfl
example : response world 0 [.i32 2] k [] 1 [] = .unsupported := rfl
example : direct world 9 [] k [] 0 [] = .unsupported := rfl
example : fromFrame ⟨Instantiation.owner,1,0,Spec.embed (start echoBody #[] 0)⟩ = none := rfl

-- The same failed call can discard the argument prefix or the
-- instruction suffix first. Neither choice may cross the inner label.
private def pendingTrap (vs : Stack) (c : Code) : Machine :=
  inside [top,outer] (.trap vs c) [] 0 []

example : Cleanup (run world request 1) (pendingTrap [] k) ∧
    Cleanup (pendingTrap [] k) (run world request 2) :=
  ⟨.cut (p := [top,outer]) (gone := [.i64 9]) (kept := []) (ls := []) (k := k)
      (f := 0) (tr := []) .refl (.inl (by decide)),
   .cut (p := [top,outer]) (gone := []) (kept := []) (ls := []) (k := k)
      (out := .stop) (f := 0) (tr := []) (.op .refl) (.inr (by decide))⟩

example : Cleanup (run world request 1) (pendingTrap [.i64 9] .stop) ∧
    Cleanup (pendingTrap [.i64 9] .stop) (run world request 2) :=
  ⟨.cut (p := [top,outer]) (gone := []) (kept := [.i64 9]) (ls := []) (k := k)
      (out := .stop) (f := 0) (tr := []) (.op .refl) (.inr (by decide)),
   .cut (p := [top,outer]) (gone := [.i64 9]) (kept := []) (ls := []) (k := .stop)
      (f := 0) (tr := []) .refl (.inl (by decide))⟩

example : Cleanup (pendingTrap [.i32 3,.i64 9] (.block k (.loop k (.cond k k k))))
    (pendingTrap [.i64 9] k) :=
  .cut (p := [top,outer]) (gone := [.i32 3]) (kept := [.i64 9]) (ls := [])
    (k := .block k (.loop k (.cond k k k))) (f := 0) (tr := [])
    (.block (.loop (.cond .refl))) (.inl (by decide))

example (x : Machine) : ¬ Cleanup x x := fun h => Nat.lt_irrefl _ (smaller h)
example : ¬ Tail k (.block k .stop) := by
  intro h
  rcases tail_smaller h with h | h
  · contradiction
  · exact Nat.lt_irrefl 1 h
example : readout (pendingTrap [.i64 9] .stop) = readout (pendingTrap [] k) := rfl
example : tick world (pendingTrap [] k) = tick world (pendingTrap [.i64 9] .stop) := rfl

-- Build the same interior step directly from the context rules.
example : FrameRule world (pendingTrap [.i32 3,.i64 9] (.block k (.loop k k)))
    (pendingTrap [.i64 9] (.loop k k)) :=
  .descend (.descend (.descend (.trapInstrs (before := [.i32 3]) (after := [.i64 9])
    (pre := .block k .stop) (rest := .loop k k) (.inl (by decide)))))

example : FrameRule world (run world request 5) (run world request 6) :=
  .trap (ls := []) (f := 0) (tr := [])
example : ¬ FrameRule world (run world request 6) (run world request 6) := by
  change ¬ FrameRule world ⟨.done .exhausted,0,[]⟩ ⟨.done .exhausted,0,[]⟩
  intro impossible
  cases impossible

-- An unmodeled instruction can diagnose an invalid frame. No rule
-- authorizes that diagnostic edge. Equivalence needs reachability.
private def badCall : Machine := inside [] (.plain [] (.op (.call 9) k)) [] 0 []
example : Move world badCall ⟨.invalid,0,[]⟩ := .inl ⟨⟨_,_,rfl⟩,rfl⟩
example : ¬ FrameRule world badCall ⟨.invalid,0,[]⟩ := by
  intro h
  cases h

section
-- An actual first-line refusal. Cut only the first instruction of
-- the loop continuation, then take the full cleanup. Both layouts
-- admit this longer execution, for any input.
open Spec.Instantiation

private def firstCut (l : Pilot.Layout) (xs : Array UInt8) : Machine :=
  let ls := match (history (.line l) xs 0 9).phase with
    | .frame locals _ => locals
    | _ => []
  inside [⟨0,some (loopCode l),.stop⟩,⟨0,none,exitCode l⟩,outer]
    (.trap [] (Wasm.seq [.eqz,.brIf 1] (loadCode l))) ls 0 []

private def splitRun (l : Pilot.Layout) (xs : Array UInt8) (n : Nat) : Machine :=
  if n < 10 then history (.line l) xs 0 n
  else if n = 10 then firstCut l xs else history (.line l) xs 0 (n-1)

private theorem splitStep (l : Pilot.Layout) (xs : Array UInt8) :
    Cleanup (history (.line l) xs 0 9) (firstCut l xs) := by
  unfold firstCut
  change Cleanup (history (.line l) xs 0 9) (inside _ (.trap [] _) _ 0 [])
  have h (ls : Stack) := Cleanup.cut
    (p := [⟨0,some (loopCode l),.stop⟩,⟨0,none,exitCode l⟩,outer])
    (gone := []) (kept := []) (ls := ls) (f := 0) (tr := [])
    (k := branchCode l) (out := Wasm.seq [.eqz,.brIf 1] (loadCode l))
    (.op .refl) (.inr (by intro eq; cases eq))
  cases l <;> exact h _

private theorem splitPrefix (l : Pilot.Layout) (xs : Array UInt8) :
    Prefix (staged (body (.line l)) xs) (startAt (body (.line l)) xs 0) (splitRun l xs) 16 := by
  refine ⟨rfl,fun i hi => ?_⟩
  by_cases cut : i = 9
  · subst i
    exact .inr (splitStep l xs)
  refine .inl ⟨?_,?_⟩
  · have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases l <;> exact ⟨_,_,rfl⟩
  · by_cases rejoin : i = 10
    · subst i
      cases l <;> rfl
    by_cases early : i < 9
    · simp only [splitRun,if_pos (by omega : i < 10),if_pos (by omega : i+1 < 10)]
      rfl
    · simp only [splitRun,if_neg (by omega : ¬ i < 10),if_neg (by omega : ¬ i+1 < 10),
        if_neg rejoin,if_neg (by omega : i+1 ≠ 10)]
      rw [show i+1-1 = i-1+1 by omega]
      rfl

private theorem exhaustedStops (s : World) :
    ¬ ∃ y, Move s ⟨.done .exhausted,0,[]⟩ y := by
  rintro ⟨m,step | part⟩
  · obtain ⟨ls,t,h⟩ := step.1
    contradiction
  · exact Nat.not_lt_zero _ (smaller part)

private theorem jointExhausted (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (path : Nat → Machine) (n : Nat) (p : Prefix (staged (body s) xs) (startAt (body s) xs 0) path n)
    (done : path n = ⟨.done .exhausted,0,[]⟩) :
    Joint (together s xs 0 path) (Schedule.limits xs) n := by
  obtain ⟨t,_,halt,proof⟩ := (schedules s xs hx 0).all path n p
  have last : t = Schedule.limits xs := by
    apply halt
    rw [done]
    exact exhaustedStops _
  rwa [← last]

example (l : Pilot.Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    Joint (together (.line l) xs 0 (splitRun l xs)) (Schedule.limits xs) 16 :=
  jointExhausted (.line l) xs hx (splitRun l xs) 16 (splitPrefix l xs) (by cases l <;> rfl)

example (l : Pilot.Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    RunsByRules (.line l) xs 0 (splitRun l xs) 16 :=
  ((rule_agreement (.line l) xs hx 0).same _ _).mpr (splitPrefix l xs)

example (l : Pilot.Layout) (xs : Array UInt8) :
    splitRun l xs 16 = history (.line l) xs 0 15 ∧
    history (.line l) xs 0 15 = ⟨.done .exhausted,0,[]⟩ := by
  cases l <;> exact ⟨rfl,rfl⟩

open Security

-- Misplaced calls must be caught even when no instruction is executed.
example : closedCode (.cond .stop (.op (.call 7) .stop) .stop) = false := rfl
example : ¬ Confined (.trap [] (.op (.call 6) .stop)) := by intro h; contradiction
example : ¬ Confined (.label ⟨0,some (.op (.call 5) .stop),.stop⟩ (.plain [] .stop)) := by
  intro h
  have := h.2.1
  contradiction
example : ¬ Confined (.reference 0 (Linking.roll ⟨[.i64],[]⟩) [.i32 1] .stop) := by
  intro h
  have e : some (Signature.mk [.i64] []) = some (Signature.mk [.i32] []) :=
    congrArg Linking.expand h.2.1
  cases e
example : targets (fun _ => inside [] (.plain [.i32 1] (.op (.call 7) .stop)) [] 1 []) 0 = [7] := rfl
example : ¬ Permitted #[1] (.lookup 1 [.i32 1]) := by intro h; have := h.1; contradiction
example : ¬ Permitted #[1] (.invoke 0 [.i32 2]) := by intro h; obtain ⟨_,e⟩ := h.2; simp at e
example : ¬ Permitted #[1] (.load (base-1)) := by intro h; have := h.1; unfold base at this; omega
example : ¬ Permitted #[1] (.load (base+1)) := by intro h; have := h.2; simp at this
example : ¬ Permitted #[] (.load base) := by intro h; have := h.2; simp at this
example : ¬ Ledger #[] 0 ⟨.done .exhausted,0,[.debit]⟩ := by
  intro h
  have := h.balance
  contradiction
example : ¬ Ledger #[1] 0 ⟨.done .exhausted,0,[.read base 3]⟩ := by
  intro h
  have := h.reads.1
  contradiction

example (l : Pilot.Layout) (xs : Array UInt8) :
    current (history (.line l) xs 0 7) = .lookup 0 [.i32 1] ∧
    current (history (.line l) xs 0 8) = .invoke 0 [.i32 1] ∧
    (readout (history (.line l) xs 0 9)).1.refused = true := by
  cases l <;> exact ⟨rfl,rfl,rfl⟩
example (l : Pilot.Layout) :
    current (history (.line l) #[10] 1 18) = .load base := by cases l <;> rfl

-- The same refusal is visible at step 15. One frame is still unwinding.
example (l : Pilot.Layout) (xs : Array UInt8) :
    readout (splitRun l xs 15) = readout (history (.line l) xs 0 15) ∧
    rawView xs (splitRun l xs 15) ≠ rawView xs (history (.line l) xs 0 15) := by
  cases l <;> refine ⟨rfl,fun h => ?_⟩ <;>
    have e := congrArg (fun v : RawView => v.machine.phase) h <;> cases e

end

end ContextControls

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

-- An out-of-catalogue body. A hypothetical private second byte
-- changes the work before a common one-byte return. The pilot never
-- assumes private data can be supplied in its Public input.
private def unequalWork : Body :=
  {echoBody with
   code :=
    seq [.get 0,.const64 1,.add,.wrap,.load8,.eqz]
      (.cond (seq [.const64 0,.set 2]) .stop
        (seq [.get 0,.const64 4294967296,.mul,.const64 1,.add,.ret]))}

private def workOn (tail : UInt8) : IO Nat := do
  let xs := #[10,tail]
  let some (result,meter) := Wasm.launch xs unequalWork 1 40
    | throw (IO.userError "branch control exhausted engine fuel")
  let .halt (.returned word) := result.pc | throw (IO.userError "branch control failed")
  require (word == Pilot.packed 1 && unpackResult xs word == some #[10]) "branch output changed"
  return meter.total

open Spec.Context Security in
private def securityControls : IO Unit := do
  let req := Packet.request 0 (some (.i32 1))
  for l in [Pilot.Layout.normal,.early] do
    let refused := history (.line l) #[10] 0
    let paid := history (.line l) #[10] 1
    let split := ContextControls.splitRun l #[10]
    let raw := fun i => rawView #[10] (paid i)
    require ((raw 7).active == .lookup 0 [.i32 1] && (raw 7).pending.isNone &&
      (raw 8).active == .invoke 0 [.i32 1] && (raw 8).pending == some (0,[.i32 1]) &&
      (raw 18).active == .load base && (raw 49).output == some #[10]) "lost raw observation"
    require ((rawView #[10] (refused 9)).refused && !(raw 9).refused) "lost raw refusal"
    let view := engineView (.line l) #[10] 1
    let m := (view 10).meter
    require ((view 3).checksLoop && (view 3).flushes && (view 9).saves &&
      (view 9).charge == 1 && m.saved == 9 && m.flushed == 9 && m.pending == 0)
      "missing engine observation"
    require (publicTrace refused 7 == [] && publicTrace refused 8 == [req] &&
      publicTrace refused 9 == [req,.refused]) "incorrect pending or refused request"
    require (publicTrace paid 8 == [req] && publicTrace paid 9 == [req,.payment] &&
      publicTrace paid 19 == [req,.payment,.read base 10]) "lost payment or read"
    for i in [:16] do
      require (publicTrace split i == publicTrace refused i) "discard changed the public trace"
    require (publicTrace split 16 == [req,.refused]) "cleanup duplicated the refusal"
  let short := history (.line .normal) #[97] 1
  let seen := [req,.payment,.read base 97,req]
  require (publicTrace short 42 == seen && publicTrace short 43 == seen ++ [.refused] &&
    publicTrace short 49 == publicTrace short 43) "lost paid prefix after a later refusal"
  let full := history (.line .normal) #[97] 2
  let extra := history (.line .early) #[97] 3
  require (publicTrace full 60 == seen ++ [.payment,.output (Pilot.packed 1)] &&
    publicTrace full 60 == publicTrace extra 60 && (full 60).credit == 0 && (extra 60).credit == 1)
    "public output or remaining credit changed"
  IO.println "Checked pending, paid, refused and split cleanup traces for both layouts."
  require (parse (binary unequalWork) == some unequalWork && valid unequalWork &&
    closedCode unequalWork.code) "malformed branch control"
  require ((← workOn 0) == (← workOn 1) + 2) "equal outputs hid unequal work"
  IO.println "Same output with unequal branch costs confirmed."

private def strings : Nat → List (Array UInt8)
  | 0 => [#[]]
  | n+1 => (strings n).flatMap fun xs => [0,10,13,255].map fun x => xs.push x

private def ruleControls : IO Unit := do
  let deep := (List.range 4).foldl (fun k _ => Code.block k .stop) Code.stop
  require (!Spec.fits deep 0 0) "excess label depth"
  require (!Spec.fits (seq [.get 0,.get 0,.get 0]) 0 0) "excess operands"
  require (Spec.fits (seq [.get 0,.get 0,.add,.get 0]) 0 0) "incorrect binary height"
  let fn : Body := ⟨[],.op (.const64 (2^64)) (.op .ret .stop)⟩
  require (valid fn && !Spec.fitsCode fn.code) "literal width and stack type conflated"
  let enter := Spec.enter Spec.pilot Spec.hosts echoBody
  require ((enter "alias_tool_main" #[] 0).isNone) "alternate entry"
  require ((Spec.allocate Spec.pilot Spec.hosts.reverse).isNone) "import permutation"
  require ((Spec.allocate Spec.pilot Spec.hosts.dropLast).isNone) "missing host"
  require ((Spec.tableInit [8] 1 0 [none] 1).isNone) "element destination bounds"
  require ((Spec.tableInit [8] 0 1 [none] 1).isNone) "element source bounds"
  require ((Spec.tableInit [8] 2 0 [none] 0).isNone) "empty segment beyond table"
  let mem := Spec.placed #[255]
  let n : Word := BitVec.ofNat 64 (2^63)
  let r := fun i vs => Spec.operation mem i .stop [] [] vs 0 []
  let .region _ _ _ [v] := (r .ltS [.i64 0,.i64 n]).focus | throw (IO.userError "lt")
  require (v == .i32 1) "signed minimum"
  let .region _ _ _ [v] := (r .add [.i64 n,.i64 n]).focus | throw (IO.userError "add")
  require (v == .i64 0) "overflow"
  let .region _ _ _ [v] := (r .load8 [.i32 1024]).focus | throw (IO.userError "load")
  require (v == .i32 255) "unsigned load"
  for i in [:256] do
    let b := UInt8.ofNat i
    let slot := fun (_ : Nat) => some b
    require (Spec.Builtin.read8 slot 65535 == some (b,BitVec.ofNat 32 i)) "last byte"
    require (Spec.Builtin.read8 slot 65536 == none) "past page"
    require (Spec.Builtin.inverse b == some i) "byte inverse"
    require (Spec.Builtin.decompose 1 i == [i]) "byte decomposition"
  require (Spec.Builtin.decompose 4 0xff807f01 == [1,127,128,255]) "byte order"
  require (Spec.Builtin.assemble [1,127,128,255] == 0xff807f01) "byte assembly order"
  let .region _ _ _ [v] := (r .wrap [.i64 0x12345678fedcba98]).focus
    | throw (IO.userError "integer wrapping")
  require (v == .i32 0xfedcba98) "wrong half retained"
  let .region _ _ _ [v] := (r .extend [.i32 0x80000000]).focus
    | throw (IO.userError "integer extension")
  require (v == .i64 0x80000000) "unexpected sign extension"
  IO.println "All 256 octets matched at the page boundary."
  let k := Code.op (.const64 42) .stop
  let lbl : List Label := [⟨k,k⟩,⟨k,.loop .stop k⟩]
  let br := Spec.operation mem (.brIf 1) k lbl [] [.i32 0xffffffff] 0 []
  let .region c [] [] [] := (Spec.many mem 2 br).focus | throw (IO.userError "br_if")
  require (c == .loop .stop k) "lost loop continuation"
  let call := Spec.operation mem (.call 0) k lbl [] [.i32 1] 0 []
  let ⟨.finished .exhausted,0,[]⟩ := Spec.many mem 5 call
    | throw (IO.userError "refusal did not discard continuations")
  let before := Schedule.focused call
  let refused := Schedule.focused (Spec.reduce mem call)
  require (before == Schedule.beginAt 0 && refused == ⟨[],0,true⟩ &&
    before != refused && Schedule.prior refused == before) "lost pending or refused debit"
  let funded := {call with credit := 1}
  let paid := Schedule.focused (Spec.reduce mem funded)
  require (paid == ⟨[.debit],0,false⟩ && Schedule.prior paid == Schedule.beginAt 1 &&
    paid != refused) "last payment confused with refusal"

private def changes (n : Nat) (first : α) (tick : α → α) (see : α → Schedule.Notice) :
    IO (Array Schedule.Notice) := do
  let mut current := first
  let mut previous := see first
  let mut path := #[previous]
  for _ in [:n] do
    current := tick current
    let next := see current
    if next != previous then
      require (Schedule.prior next == previous) "skipped observation"
      path := path.push next
      previous := next
  return path

private def nestedRun (fn : Body) (xs : Array UInt8) (b : Nat) (expected : Config) :
    IO (Array Schedule.Notice) := do
  let some (store,initialFrame) := Spec.Context.enterNested Spec.pilot fn xs b
    | throw (IO.userError "nested entry refused")
  let mut current := initialFrame
  let mut previous := Schedule.beginAt b
  let mut path := #[previous]
  for _ in [:14 * nWasm xs] do
    match current.phase with
    | .done _ => break
    | .invalid => throw (IO.userError "invalid nested instruction")
    | .frame .. => pure ()
    let (now,request) := Spec.Context.readout current
    let next := Spec.Context.tick store current
    let (after,req) := Spec.Context.readout next
    if let some (address,vs) := request then
      require (address == 0 && vs.head? == some (.i32 1)) "unexpected request"
      let target : Schedule.Notice := match now.fuel with
        | 0 => ⟨now.events,0,true⟩
        | f+1 => ⟨.debit :: now.events,f,false⟩
      require (req.isNone && after == target) "incorrect nested response"
    if xs.size ≤ 4 && previous != after then
      require (Schedule.prior after == previous) "nested trace skipped an observation"
      path := path.push after
      previous := after
    current := next
  let .done r := current.phase | throw (IO.userError "nested reductions did not finish")
  let .halt answer := expected.pc | throw (IO.userError "expected terminal state")
  require (r == answer && current.credit == expected.fuel && current.events == expected.trace)
    "nested result or trace mismatch"
  return path

private def schedule (s : Subject) (fn : Body) (xs : Array UInt8) (b : Nat)
    (nested : Array Schedule.Notice) : IO Unit := do
  let t := Schedule.limits xs
  let p := source s
  let init := Transition.next (initial p xs b)
  let a ← changes t.a init (fun r => match r with
    | .next state => Functional.step p state
    | _ => r) Schedule.sourceNotice
  let m ← changes t.m (.aligned init) (Lowering.tick (Lowering.lower p)) Schedule.meterNotice
  let first := start fn xs b
  let w ← changes t.w first (Wasm.step xs) Schedule.wasmNotice
  let f ← changes t.f (Spec.embed first) (Spec.reduce (Spec.placed xs)) Schedule.focused
  require (a == m && m == w && w == f && f == nested) "joint schedule mismatch"
  let some final := a.back? | throw (IO.userError "empty schedule")
  require (final.refused == (b < need s xs) && final.fuel == b - need s xs)
    "incorrect payment or refusal"

private def compare (s : Subject) (fn : Body) (xs : Array UInt8) (b : Nat) : IO Unit := do
  let t := air s xs b (nAir xs)
  let some (w, meter) := launch xs fn b (nWasm xs) | throw (IO.userError "engine refusal")
  let some e := Spec.enter Spec.pilot Spec.hosts fn "tool__tool_main" xs b
    | throw (IO.userError "failed to link")
  require (e.store.slots == [some 8] && e.store.segment.isEmpty &&
    e.store.bump == base + xs.size) "initialization mismatch"
  let ⟨.finished r,f,tr⟩ := Spec.many e.memory (7 * nWasm xs) e.state
    | throw (IO.userError "focused reduction did not finish")
  let .halt result := w.pc | throw (IO.userError "engine model did not halt")
  require (r == result && f == w.fuel && tr == w.trace) "focused semantics mismatch"
  let nested ← nestedRun fn xs b w
  if xs.size ≤ 4 then schedule s fn xs b nested
  let i := xs.findIdx (· == 10)
  let used := match s with
    | .echo => 12
    | .line _ =>
      if b < i+1 then 9 + 33*b else 3 + 33*i + (if i = xs.size then 20 else 43)
  require (meter.total == used && meter.saved == used) "Wasm engine charge mismatch"
  require (Pilot.visible t.finalState.trace == w.trace && t.finalState.fuel == w.fuel)
    "Wasm prefix or budget mismatch"
  match t, w.pc with
  | .done a st, .halt (.returned v) =>
    let bytes := unpackResult xs v
    require (a == v && output st a == bytes && bytes == some (outputBytes s xs))
      "Wasm ABI mismatch"
  | .failed .exhausted _, .halt .exhausted =>
    require (w.fuel == 0 && b < need s xs) "unexplained refusal"
  | _, _ => throw (IO.userError "Wasm outcome mismatch")

private def flipBit (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ 1) h else b

private def edit (fn before after : Bytes) : IO ByteArray := do
  let sites := (List.range fn.length).filter fun i => (fn.drop i).take before.length == before
  let [i] := sites | throw (IO.userError "edit site drift")
  let changed := fn.take i ++ after ++ fn.drop (i+before.length)
  return (declarations ++ wasmSection 10 (1 :: sized changed) ++ profile).toByteArray

private def mutations (fn : Bytes) (accept : ByteArray → Bool) : IO Unit := do
  let charge : Bytes := [65,1,16,0]
  let edits : List (Bytes × Bytes × Bool) := [
    ([83],[84],false),                                        -- unsigned less-than
    ([66,10],[66,13],true),                                    -- CR
    ([13,1],[13,0],true),                                      -- back edge instead of exit
    ([13,1],[13,2],false),                                     -- branch to function
    ([45,0,0],[45,0,1],false),                                 -- load offset
    ([45,0,0],[44,0,0],false),                                 -- sign extension
    ([173],[172],false),
    ([16,0],[16,4],false),                                     -- alloc
    ([16,0],[17,0,0],false),                                   -- indirect call
    (charge,[],true),
    (charge,charge ++ charge,true),
    (charge,[65,0,16,0],true),
    (charge,[65,2,16,0],true),
    ([32,2,32,1,83,33,3] ++ charge, charge ++ [32,2,32,1,83,33,3], true),
    ([66,10],[66,138,0],false),                                -- redundant signed LEB
    ([66,10],[66,128,128,128,128,128,0],false),
    ([32,11,126],[32,11,124],true),                            -- output packing
    ([32,11,126],[32,11,128],false),                           -- division
    ([32,11,126],[32,127,126],false),                          -- local index
    ([32,11,126],[32,3,126],false),                            -- i32 in i64.mul
    ([32,11,126],[32,11,126,0],false)]                         -- extra trap
  require (edits.length == 21) "Wasm edit count"
  for (before,after,typedEdit) in edits do
    let changed ← edit fn before after
    let admitted := (parse changed.data.toList).any valid
    require (admitted == typedEdit) s!"wrong validation stage for {before} → {after}"
    require (!accept changed) "altered Wasm subject accepted"

private def exercise (root : System.FilePath) (key : String) (s : Subject)
    (inputs : List (Array UInt8)) : IO (Nat × Nat) := do
  let load := fun suffix => IO.FS.readBinFile (root / (key ++ "." ++ suffix))
  let a0 ← load "air"
  let a1 ← load "a1"
  let a2 ← load "a2"
  let sel ← load "entry"
  let raw ← load "wasm"
  let absent ← load "outer"
  let gate := check s a0 a1 a2
  let accept := fun inner => gate sel inner absent
  require (accept raw) s!"Wasm proof subject mismatch {key}"
  require (!accept (binary unequalWork).toByteArray) s!"accepted unequal-work branch for {key}"
  let some fn := parse raw.data.toList | throw (IO.userError "lost Wasm body")
  let cold := freshRequest raw.data.toList
  let warm := {cold with hit := some ⟨raw.data.toList,fn⟩}
  let run := invoke s a0 a1 a2 sel raw absent
  let other := if key == "echo" then lineBody .early else echoBody
  let wrong := binary other
  let bad := [{cold with normalized := wrong}, {cold with supplied := wrong},
    {cold with host := []}, {cold with host := profile.dropLast},
    {cold with exportName := "alias_tool_main"}, {cold with functionIndex := 7},
    {cold with outerRing := true}, {cold with grantCount := 1},
    {warm with hit := some ⟨wrong,fn⟩}, {warm with hit := some ⟨raw.data.toList,other⟩}]
  require (bad.length == 10) "missing invocation edits"
  for req in bad do
    require ((run req #[10] 1).isNone) "unbound invocation"
  require ((run cold (Array.replicate 4097 0) 1).isNone) "oversize input"
  require ((run warm #[] (2^64)).isNone) "out of range budget"
  for xs in [#[10,0,255], #[], #[13,255,10]] do
    for b in [0,1,2^64-1] do
      let some (a,ma) := run cold xs b | throw (IO.userError "cold refusal")
      let some (z,mz) := run warm xs b | throw (IO.userError "warm refusal")
      let .halt r := a.pc | throw (IO.userError "cold timeout")
      let .halt t := z.pc | throw (IO.userError "warm timeout")
      require (r == t && a.fuel == z.fuel && a.trace == z.trace && ma.total == mz.total)
        "cache disagreement"
  for i in [:raw.size] do
    require (!accept (flipBit raw i)) s!"accepted changed {key} Wasm at {i}"
  for i in [:sel.size] do
    require (!gate (flipBit sel i) raw absent) s!"accepted changed {key} entry at {i}"
  require (!gate sel raw raw) "outer module accepted"
  for other in ["echo","line","advance","omit","empty","stuck"] do
    if other != key then
      require (!accept (← IO.FS.readBinFile (root / (other ++ ".wasm")))) "swapped subject"
  let bytes := raw.data.toList
  let rest := bytes.drop declarations.length
  -- Start section before the element segment. A second custom section
  -- or even a single trailing byte must fail the canonical parser.
  let atElem := declarations.length - 11
  for changed in [bytes.take atElem ++ [8,1,0] ++ bytes.drop atElem, bytes ++ profile,
      declarations ++ [10,128,128,0] ++ rest.drop 2, bytes.dropLast, bytes ++ [0]] do
    require ((parse changed).isNone && !accept changed.toByteArray) "bad Wasm framing"
  if key == "line" then
    let some (1 :: code, _) := frame (rest.drop 1) | throw (IO.userError "missing code")
    let some (func, []) := frame code | throw (IO.userError "missing function")
    mutations func accept
  let mut schedules := 0
  for xs in inputs do
    let n := need s xs
    compare s fn xs n
    if n > 0 then compare s fn xs (n-1)
    if xs.size ≤ 4 then
      schedules := schedules + 1
      if n > 0 then
        schedules := schedules + 1
  return (raw.size + sel.size,schedules)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  ruleControls
  securityControls
  let corpus := (List.range 5).flatMap strings ++
    [Array.replicate 136 97, Array.replicate 4096 97, (Array.replicate 4095 255).push 10]
  require (corpus.length == 344) "changed Wasm input count"
  let (a,sa) ← exercise dir "echo" .echo corpus
  let (b,sb) ← exercise dir "line" (.line .normal) corpus
  let (c,sc) ← exercise dir "advance" (.line .early) corpus
  require (sa == 341 && sb == 682 && sc == 682) "incomplete schedule sample"
  require (a+b+c == 2221) "unexpected total image size"
  let c := start (lineBody .normal) #[] 1
  require ((engine #[] 4 c ⟨0,limit-2,0⟩).isNone) "missing loop fuel check"
  require ((engine #[] 4 c ⟨0,limit-3,0⟩).isSome) "premature loop fuel check"
  IO.println "Wasm replay passed. 2221 byte changes, 21 code edits, 15 framing edits, 15 swaps and 3 outer modules rejected."
  IO.println "Wasm matched AIR on 1032 funded and 688 underfunded executions."
  IO.println "1720 focused executions matched including outcomes, observations and budgets."
  IO.println "1720 nested executions matched including outcomes, observations and budgets."
  IO.println "1705 short schedules matched across AIR, metered AIR, Wasm, focused and nested reductions."
  IO.println "Invocation model passed 27 cold/warm pairs and 36 refusals."
