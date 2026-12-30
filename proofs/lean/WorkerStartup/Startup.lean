import WorkerStartup.Release

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Entry where
  op : Opening
  release : Release
  dispatch : Dispatch
  companionPin : Digest
  boundRecords : List Digest
  elapsed : Nat

/-- The internal endpoint is already live. No handler can obtain it until
    both the record gate and the final outer deadline have passed. -/
def finish (allowed : Bool) (elapsed : Nat) : Trace :=
  if !allowed then
    ⟨["publish","record","withdraw"],unproved,true,true⟩
  else if elapsed < wall then
    ⟨["publish","record","late","issue"],none,true,true⟩
  else ⟨["publish","record","late","withdraw"],unmet,true,true⟩

theorem finish_ok (allowed : Bool) (ns : Nat) :
    (finish allowed ns).error = none ↔ allowed = true ∧ ns < wall := by
  by_cases time : ns < wall <;> cases allowed <;> simp [finish,time,unmet,unproved]

theorem post_failure {allowed ns} (err : (finish allowed ns).error ≠ none) :
    (finish allowed ns).published = true ∧
    (finish allowed ns).events.getLast? = some "withdraw" ∧
    "issue" ∉ (finish allowed ns).events := by
  by_cases time : ns < wall <;> cases allowed <;> simp [finish,time] at err ⊢

def retained (t : Trace) : Trace := {t with reserved := true}

def pipeline (o : Opening) (key : Nat) (p : Policy) (rest : List Check)
    (allowed : Bool) (ns : Nat) : Trace :=
  visit (opening o key p) (retained (visit rest (finish allowed ns)))

theorem pipeline_iff (o key p rest allowed ns) :
    (pipeline o key p rest allowed ns).error = none ↔
    good (opening o key p) ∧ good rest ∧ allowed = true ∧ ns < wall := by
  simp only [pipeline,visit_iff,retained,finish_ok]

theorem reservation_iff (o key p rest allowed ns) :
    (pipeline o key p rest allowed ns).reserved = true ↔ good (opening o key p) := by
  by_cases ok : good (opening o key p)
  · rw [pipeline,visit_ok ok]; exact iff_of_true rfl ok
  · unfold pipeline
    rw [(stopped ok _ (finish false 0)).2.1]
    simp [ok]

theorem publication_iff (o key p rest allowed ns) :
    (pipeline o key p rest allowed ns).published = true ↔
    good (opening o key p) ∧ good rest := by
  by_cases ok : good (opening o key p)
  · rw [pipeline,visit_ok ok]
    change (visit rest (finish allowed ns)).published = true ↔ _
    by_cases later : good rest
    · rw [visit_ok later]
      change (finish allowed ns).published = true ↔ _
      by_cases time : ns < wall <;> cases allowed <;> simp [finish,time,later,ok]
    · rw [(stopped later _ (finish false 0)).2.2]
      simp [later]
  · unfold pipeline
    rw [(stopped ok _ (finish false 0)).2.2]
    simp [ok]

theorem append_checks (xs ys : List Check) : good (xs ++ ys) ↔ good xs ∧ good ys := by
  induction xs with
  | nil => simp [good]
  | cons x _ ih => rcases x with ⟨_,_⟩; simp [good,ih,and_assoc]

def replyTo (d : Endpoint) (p : Program) (z : Digest) (u : Run) :=
  let frame := wire (packet d z .install)
  transport frame (exchange p u frame)

def plan (a : Entry) (key : Nat) (d : Endpoint) (hash : HashFrame) (tag : Digest)
    (response : Outcome) :=
  let before := load a.release (hash d.frozen.original.companion == a.companionPin)
  let reply := checkReply tag a.dispatch response
  let install := launch a.dispatch key (generation d) reply
  pipeline a.op key d.frozen.policy (before ++ install)
    (a.boundRecords.contains (hash d.held.record)) a.elapsed

def run (a : Entry) (t : Approval.Context) (d : Endpoint) (p : Program)
    (z : Digest) (u : Run) : Trace :=
  plan a (readBE t.domain.val) d p.build.hash (p.build.hash (wire (packet d z .install)))
    (replyTo d p z u)

variable {a : Entry} {t : Approval.Context} {d : Endpoint} {p : Program} {z : Digest} {u : Run}

theorem consumed (ok : (run a t d p z u).reserved = true) :
    Reserved a.op (readBE t.domain.val) d.frozen.policy := by
  unfold run plan at ok
  exact reserved ((reservation_iff ..).mp ok)

theorem event (xs : List Check) (t : Trace) (fresh : "issue" ∉ xs.map Prod.fst) :
    "issue" ∈ (visit xs t).events ↔ good xs ∧ "issue" ∈ t.events := by
  induction xs with
  | nil => simp [visit,good]
  | cons h _ ih =>
    rcases h with ⟨name,f⟩
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    cases f <;> simp [visit,good,fresh.1,ih fresh.2]

theorem finish_issue (b time) :
    "issue" ∈ (finish b time).events ↔ (finish b time).error = none := by
  cases b <;> by_cases timely : time < wall <;> simp [finish,timely,unproved,unmet]

theorem issued (a t d p z u) :
    "issue" ∈ (run a t d p z u).events ↔ (run a t d p z u).error = none := by
  unfold run plan pipeline
  rw [event _ _ (by simp [opening])]
  simp only [retained,visit_iff]
  rw [event _ _ (by simp [load,launch]),finish_issue]

theorem late_failure (published : (run a t d p z u).published = true)
    (bad : (run a t d p z u).error ≠ none) :
    (run a t d p z u).reserved = true ∧
    (run a t d p z u).events.getLast? = some "withdraw" ∧
    "issue" ∉ (run a t d p z u).events := by
  refine ⟨?_,?_,fun mem => bad ((issued ..).mp mem)⟩
  · unfold run plan at published ⊢
    exact (reservation_iff ..).mpr ((publication_iff ..).mp published).1
  unfold run plan at *
  obtain ⟨h₁,h₂⟩ := (publication_iff ..).mp published
  simp only [pipeline,visit_ok h₁,retained,visit_ok h₂] at bad ⊢
  generalize a.boundRecords.contains (p.build.hash d.held.record) = accepted at *
  by_cases time : a.elapsed < wall <;> cases accepted <;>
    simp [finish,time,List.getLast?_append] at bad ⊢

end WorkerStartup
