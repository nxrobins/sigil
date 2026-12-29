import HttpHost.Contract

namespace HttpWatch
open HttpHost

inductive Message where
  | hop
  | done (a : Answer)
  deriving DecidableEq, Repr

inductive Task where
  | attempt (q : Request)
  | body (b : Read)
  | post (m : Message)
  | dropGuard
  | dropSender
  deriving DecidableEq, Repr

def message : Task → Option Message
  | .post m => some m
  | _ => none

def request : Task → Option Request
  | .attempt q => some q
  | _ => none

def finishTasks : Option Answer → List Task
  | none => []
  | some a => [.post (.done a)]

/-- Post a heartbeat after a validated redirect, even on the last
    iteration. The body callback posts before the first body byte. -/
def tasks (p : Parser) (g : Grants) (v : Peer) : Nat → Nat → Request → List Task
  | 0,_,_ => [.post (.done (.deny (-310)))]
  | n+1,i,q =>
    .attempt q :: match step p g q (v i q) with
    | .pending => []
    | .failed e => [.post (.done (.deny e))]
    | .body b => [.post .hop,.body b] ++ finishTasks (finish b)
    | .follow r => .post .hop :: tasks p g v n (i+1) r

def mail (w : Work) :=
  List.replicate w.beats Message.hop ++ w.done.toList.map Message.done

theorem sender (p g v n i q) :
    let xs := tasks p g v n i q
    let w := run p g v n i q
    xs.filterMap message = mail w ∧ xs.filterMap request = w.requests ∧
    Task.dropGuard ∉ xs ∧ Task.dropSender ∉ xs := by
  induction n generalizing i q with
  | zero => simp [tasks,run,mail,message,request]
  | succ n ih =>
    simp only [tasks,run]
    cases step p g q (v i q)
    · simp [message,request,mail]
    · simp [message,request,mail]
    · rename_i r
      obtain ⟨e,f,j,k⟩ := ih (i+1) r
      simp [message,request,mail,prepend,List.replicate_succ,e,f,j,k]
    · rename_i b
      cases h : finish b <;> simp [h,finishTasks,message,request,mail,List.replicate_succ]

structure Job where
  parser : Parser
  grants : Grants
  peer : Peer
  initial : Request
  /-- With no final message the worker either remains pending forever,
      or exits without posting a result after the recorded operations. -/
  abandoned : Bool := false

def Job.work (j : Job) := run j.parser j.grants j.peer 6 0 j.initial
def Job.actions (j : Job) := tasks j.parser j.grants j.peer 6 0 j.initial
def Job.exits (j : Job) := j.work.done.isSome || j.abandoned
def Job.script (j : Job) := j.actions ++
  if j.exits then [Task.dropGuard,.dropSender] else []

theorem transcript (j : Job) :
    j.script.filterMap message = mail j.work ∧ j.script.filterMap request = j.work.requests := by
  have h := sender j.parser j.grants j.peer 6 0 j.initial
  unfold Job.script Job.actions Job.work
  rw [List.filterMap_append,List.filterMap_append,h.1,h.2.1]
  split <;> simp [message,request]

theorem max_hops (j : Job) : j.work.beats ≤ 6 :=
  Nat.le_trans (budget ..).1 (budget ..).2

theorem last_guard (j : Job) :
    Task.dropGuard ∉ j.actions ∧ Task.dropSender ∉ j.actions :=
  (sender ..).2.2

theorem sub_map {α β : Type} (f : α → Option β) {xs ys}
    (sub : xs <+: ys) : xs.filterMap f <+: ys.filterMap f := by
  obtain ⟨t,rfl⟩ := sub
  rw [List.filterMap_append]
  exact List.prefix_append ..

theorem attempts {j : Job} (granted : Authorized j.grants j.initial.url j.initial.method)
    {ts} (sub : ts <+: j.script) :
    let qs := ts.filterMap request
    qs.length ≤ 6 ∧ (∀ a ∈ qs, Authorized j.grants a.url a.method) ∧
    (∀ a ∈ qs.drop 1, a.fields = []) := by
  have part := sub_map request sub
  rw [(transcript j).2] at part
  refine ⟨Nat.le_trans part.length_le (budget ..).2, prefix_safe granted part,?_⟩
  have tail := empty_tail j.parser j.grants j.peer 6 0 j.initial
  change ∀ a ∈ j.work.requests.drop 1, a.fields = [] at tail
  obtain ⟨rest,eq⟩ := part
  rw [← eq] at tail
  cases hxs : ts.filterMap request with
  | nil => simp
  | cons a xs =>
    rw [hxs] at tail
    intro q h
    simp at h
    exact tail q (by simp [h])

end HttpWatch
