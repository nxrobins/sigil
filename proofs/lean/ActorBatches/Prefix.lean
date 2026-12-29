import ActorBatches.Drain

namespace ActorBatches
open ActorTransfer

def clean (e : Event) : Bool := (fault e).isNone

/-- The previous successes are retained even when the API returns only
    an error. The final failing event is the first unrecovered failure. -/
def explains (limit : Nat) (es : List Event) : Answer → Prop
  | .ok n => es.length = limit ∧ n = es.length ∧ es.all clean = true
  | .error f => ∃ before last, es = before ++ [last] ∧ before.all clean = true ∧ fault last = some f

theorem cons_explains {b : Batch} {n e} (rest : explains n b.events b.reply)
    (h : fault e = none) : explains (n+1) (prepend e b).events (prepend e b).reply := by
  cases b with
  | mk t es ans =>
    cases ans with
    | ok v => simp [explains,prepend,clean,h] at rest ⊢;exact rest
    | error f =>
      obtain ⟨xs,last,eq,good,bad⟩ := rest
      refine ⟨e::xs,last,?_,?_,bad⟩
      · exact congrArg (List.cons e) eq
      simp [good,show clean e = true from by simp [clean,h]]

structure Exact (s : Service) (n : Nat) (b : Batch) : Prop where
  bounded : b.events.length ≤ min n s.queue.length
  stopped : explains (min n s.queue.length) b.events b.reply
  removed : b.events.flatMap Event.remove = s.queue.take b.events.length
  pending : b.final.queue = s.queue.drop b.events.length
  combined : run s (List.replicate b.events.length Cmd.pump) = (b.final,b.events)

theorem vacuous (s : Service) (n) (no : min n s.queue.length = 0) : Exact s n (empty s) := by
  constructor <;> simp [empty,explains,no,run]

theorem batch_exact {s : Service} (ok : sound s) (n : Nat) : Exact s n (batch s n) := by
  induction n generalizing s with
  | zero => exact vacuous s 0 (by simp)
  | succ n ih =>
    cases q : s.queue with
    | nil =>
      rw [batch,q]
      exact vacuous s _ (by simp [q])
    | cons j js =>
      have bound : min (n+1) s.queue.length = min n js.length + 1 := by
        rw [q,List.length_cons]; omega
      obtain ⟨t,e,eq⟩ := show ∃ t e, deliver {s with queue := js} j = (t,e) from ⟨_,_,rfl⟩
      have h := deliver_ok (shorter ok q) j
      rw [eq] at h
      obtain ⟨good,queue,_,pop,_⟩ := h
      change t.queue = js at queue
      change e.remove = [j] at pop
      simp only [batch,q,eq]
      cases f : fault e with
      | some reason =>
        constructor
        · simp only [bound,List.length_singleton];omega
        · exact ⟨[],e,rfl,rfl,f⟩
        · simp [pop,q]
        · simp [queue,q]
        · simp [run,next,q,eq]
      | none =>
        obtain ⟨len,out,removed,pending,combined⟩ := ih good
        rw [queue] at len out removed pending
        constructor
        · simp [bound,prepend,len]
        · rw [bound]; exact cons_explains out f
        · simp [prepend,pop,removed,q]
        · simp [prepend,pending,q]
        · simp [prepend,List.replicate_succ,run,next,q,eq,combined]

theorem first_failure {s n f} (ok : sound s) (err : (batch s n).reply = .error f) :
    let b := batch s n
    ∃ prior last, b.events = prior ++ [last] ∧ prior.all clean = true ∧
      fault last = some f ∧ prior.length < n ∧
      b.final.queue = s.queue.drop (prior.length+1) ∧
      run s (List.replicate (prior.length+1) Cmd.pump) = (b.final,prior ++ [last]) := by
  obtain ⟨bound,stopped,_,pending,combined⟩ := batch_exact ok n
  rw [err] at stopped
  obtain ⟨prior,last,eq,h,t⟩ := stopped
  rw [eq,List.length_append,List.length_singleton] at bound pending combined
  exact ⟨prior,last,eq,h,t,by omega,pending,combined⟩

theorem positive {s n} (ok : sound s) (q : s.queue ≠ []) (lim : 0 < n) :
    0 < (batch s n).events.length := by
  have out := (batch_exact ok n).stopped
  have avail : 0 < s.queue.length := by cases qq : s.queue <;> simp_all
  cases r : (batch s n).reply with
  | ok k => rw [r] at out;rw [out.1];omega
  | error f =>
    rw [r] at out
    obtain ⟨prior,last,eq,_⟩ := out
    simp [eq]

end ActorBatches
