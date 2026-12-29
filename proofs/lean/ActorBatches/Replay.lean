import ActorBatches.Schedule

namespace ActorBatches
open ActorTransfer

structure Resident where
  buffer : Buffer
  size : Nat
  deriving DecidableEq, Repr

def read (s : Resident) := view s.buffer
def Valid (s : Resident) := sound (read s) ∧ s.size = (read s).queue.length
def start (o : Origin) : Resident := ⟨⟨install o,[]⟩,o.queue.length⟩

theorem installed (o) : read (start o) = install o := by
  simp [read,start,view,install]

theorem valid_start : Valid (start readyHost) := by
  unfold Valid
  rw [installed]
  exact ⟨born,rfl⟩

def step (s : Resident) : Call → Option (Resident × Receipt)
  | .post t =>
    if s.size < 65536 then
      some (⟨⟨s.buffer.front,t.job :: s.buffer.back⟩,s.size+1⟩,.submission t (.accepted t.job))
    else some (s,.submission t .full)
  | .service n => do
    let c ← drainFast s.buffer 0 [] n
    return (⟨c.state,s.size-c.trace.length⟩,.drained n c.trace c.ans)

theorem step_exact {s} (ok : Valid s) {a} (legal : fits a = true) :
    ∃ u r, step s a = some (u,r) ∧ turn (read s) a = (read u,r) ∧ Valid u := by
  have good := (linearize ok.1 a).2.2
  cases a with
  | post t =>
    rw [post_exact legal] at good ⊢
    rw [step,ok.2]
    by_cases room : (read s).queue.length < 65536
    · simp only [if_pos room] at good ⊢
      let u : Resident := ⟨⟨s.buffer.front,t.job :: s.buffer.back⟩,(read s).queue.length+1⟩
      have eq : read u = {(read s) with queue := (read s).queue ++ [t.job]} := by
        simp [u,read,view]
      refine ⟨u,_,rfl,by rw [eq],?_,?_⟩
      · rw [eq];exact good
      · rw [eq];simp [u]
    simp only [if_neg room]
    exact ⟨_,_,rfl,rfl,ok⟩
  | service n =>
    have fired := batched ok.1 n
    cases hit : drainFast s.buffer 0 [] n with
    | none => rw [hit] at fired;contradiction
    | some c =>
      rw [hit,Option.map_some] at fired
      have eq : batch (read s) n = unwrap c := (Option.some.inj fired).symm
      have q := (batch_exact ok.1 n).pending
      simp only [turn,eq,unwrap] at good q ⊢
      rw [step,hit]
      refine ⟨⟨c.state,s.size-c.trace.length⟩,_,rfl,rfl,good,?_⟩
      change s.size - c.trace.length = (view c.state).queue.length
      rw [q,List.length_drop,ok.2]

/-- Both the schedule and the inner drain loops use tail calls. -/
def walk (s : Resident) (past : List Receipt) : List Call → Option (Resident × List Receipt)
  | [] => some (s,past.reverse)
  | a::xs => do
    let (t,r) ← step s a
    walk t (r::past) xs

theorem walk_exact {s xs} (ok : Valid s) (legal : xs.all fits = true) (past) :
    ∃ t, Valid t ∧ read t = (historyOf (read s) xs).1 ∧
      walk s past xs = some (t,past.reverse ++ (historyOf (read s) xs).2) := by
  induction xs generalizing s past with
  | nil => exact ⟨s,ok,rfl,by simp [walk,historyOf]⟩
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true _ _ |>.mp legal
    obtain ⟨t,r,doStep,eq,v⟩ := step_exact ok first
    obtain ⟨u,valid,last,done⟩ := ih v tail (r::past)
    exact ⟨u,valid,by simp [historyOf,eq,last],by simp [historyOf,eq,walk,doStep,done]⟩

def actual (xs : List Call) : Option (Service × List Receipt) := do
  let origin ← launch.map extract
  let (endState,items) ← walk (start origin) [] xs
  return (read endState,items)

def origin := install readyHost
def result (xs : List Call) := historyOf origin xs

theorem actual_exact {xs} (fit : xs.all fits = true) :
    actual xs = some (result xs) := by
  obtain ⟨t,_,endEq,runEq⟩ := walk_exact valid_start fit []
  rw [installed] at endEq runEq
  simp [actual,start_exact,runEq,endEq,result,origin]

end ActorBatches
