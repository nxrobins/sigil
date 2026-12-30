import HttpBody.Origin
import HttpBody.Terminal

namespace HttpBody
open HttpHost HttpWatch HttpExchange
open KeyValue (Bytes valueCap)

theorem at_start {xs b} (mem : Op.start b ∈ List.filterMap observe xs) :
    ∃ pre flag post, xs.filterMap project =
      (pre ++ [.signal (.worker (.body b) flag)]) ++ post := by
  obtain ⟨x,h,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
  simp only [List.filterMap_append,List.filterMap_cons]
  unfold observe at eq
  split at eq <;> cases eq
  rename_i flag
  exact ⟨pre.filterMap project,flag,post.filterMap project,by simp [project]⟩

def Source (a : Admission) (j : Job) (fmt : Format) (xs : List Tick) (b : Read) :=
  j.work.read = some b ∧
  ∃ pre post s t, ∃ f : Flight, ∃ status loc,
    xs.filterMap project = (pre ++ [.signal (.worker (.body b) none)]) ++ post ∧
    execution a j fmt (pre ++ [.signal (.worker (.body b) none)]) = some (s,t) ∧
    t.live = none ∧ f.index + 1 = t.closed.length ∧ status < 300 ∧
    t.closed[f.index]? = some (f,.response status loc b) ∧
    j.peer f.index f.intended = .response status loc b ∧
    f.endpoint = some f.intended ∧ AtUse j f.intended

theorem authorized {pkg p g c v r a abort fmt xs vs ans t q b}
    (ok : HttpExchange.inspect pkg p g c v r a abort fmt (xs.filterMap project) vs = some (ans,t))
    (ready : prepare p g c = .pass q)
    (mem : Op.start b ∈ xs.filterMap observe) :
    reserve (a.schedule 0) = .held ∧ Source a (subject p g v q abort) fmt xs b := by
  obtain ⟨pre,flag,post,h⟩ := at_start mem
  rcases ans with ⟨n,view⟩
  by_cases held : reserve (a.schedule 0) = .held
  · obtain ⟨u,runs⟩ := issued ok ready held
    rw [h] at runs
    obtain ⟨s,w,first,_⟩ := every_cut runs
    obtain ⟨rfl,idle,read,_,f,status,loc,_,_,_,len,small,found,resp,bound,used⟩ :=
      Origin.origin ready first
    exact ⟨held,read,pre,post,s,w,f,status,loc,h,first,idle,len,small,found,resp,bound,used⟩
  · have bad := (blocked ok held).1
    simp [h] at bad

theorem worker_end {p g v n i q b} (seen : (run p g v n i q).read = some b) :
    (run p g v n i q).done = finish b := by
  induction n generalizing i q with
  | zero => contradiction
  | succ n ih =>
    rw [run] at seen ⊢
    cases eq : step p g q (v i q) <;> rw [eq] at seen <;> try contradiction
    · exact ih seen
    · cases seen; rfl

theorem response {pkg p g c v r a abort fmt xs vs n view t q b}
    (ok : HttpExchange.inspect pkg p g c v r a abort fmt (xs.filterMap project) vs =
      some ((n,view),t))
    (ready : prepare p g c = .pass q)
    (mem : Op.start b ∈ xs.filterMap observe) :
    let j := subject p g v q abort
    Source a j fmt xs b ∧
    view = applyAnswer c r (if j.work.beats < n then (outcome valueCap b).getD (.deny (-502))
      else .deny (-502)) := by
  obtain ⟨held,src⟩ := authorized ok ready mem
  obtain ⟨_,_,e,prep,exec,_,rfl,rfl⟩ := HttpWatch.accepts.mp (accepted.mp ok).1
  rw [ready] at prep
  cases prep
  obtain ⟨_,_,_,_,_,_,eq⟩ := run_result exec held
  refine ⟨src,?_⟩
  rw [← eq,host_answer,← worker_end src.1]
  exact congrArg (applyAnswer c r) observed

end HttpBody
