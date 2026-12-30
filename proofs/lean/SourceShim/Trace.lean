import SourceShim.Visibility

namespace SourceShim
open HostSources

theorem silent_transfer (i r xs) :
    ((store i r xs).effects.filterMap visible) = [] := by
  simp only [store]
  repeat' first | rfl | split
  all_goals simp [visible]

theorem silent_writes (g i s a) :
    (predict g i s a).writes.filterMap visible = [] := by
  simp only [predict]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases g with
  | denied => rfl
  | fixed => exact silent_transfer ..
  | live =>
    simp only [generate,offered]
    cases s.entropy
    · rfl
    · simp only
      split
      · exact silent_transfer ..
      · rfl

def signal (d : Plan) : Tag → Option Trace
  | .entry => some (.entry (test d.route .allowed))
  | .exitSite => some (.exit d.code d.n)
  | _ => none

theorem diagnostic {d : Plan} (quiet : d.writes.filterMap visible = []) (ts : List Tag) :
    (ts.flatMap (effect d)).filterMap visible = ts.filterMap (signal d) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.filterMap_append,ih,List.filterMap_cons]
    cases t <;> first | rfl | simp only [effect,signal,quiet] <;> first | rfl | split <;> rfl

open HostSources.Coupling

theorem count_eq {k l i j} (same : kind k = kind l) (p : Pair) :
    (predict k i (req true p).2 p.arg).n = (predict l j (req false p).2 p.arg).n := by
  cases k <;> cases l <;> simp only [kind,reduceCtorEq] at same
  all_goals try contradiction
  · rfl
  · simp only [predict,reduceCtorEq,if_false]
    split
    · rfl
    split
    · rfl
    simp only [generate,offered,req,if_true,if_false,Bool.false_eq_true]
    cases p.first <;> cases p.second <;> simp only [placed] <;> repeat' first | rfl | split
  · simp only [predict,reduceCtorEq,if_false]
    repeat' first | rfl | split

/-- Every pair of matching cuts yields the same typed random events.
    Neither payload bytes nor the cached state are provided to the sink. -/
theorem same_events {k l i j} (same : kind k = kind l)
    (eq : shape i = shape j) (p : Pair) (h vs) :
    let d := predict k i (req true p).2 p.arg
    let e := predict l j (req false p).2 p.arg
    (vs <+: d.path ↔ vs <+: e.path) ∧
    (d.result vs).map Result.code = (e.result vs).map Result.code ∧
    drawSignals h (d.log vs) = drawSignals h (e.log vs) := by
  have route := equality_of_routes same eq p
  have codes := congrArg (fun v : MetaView => v.2.1) (one_call same eq p)
  have code := (Plan.full (meaning k i (req true p).2 p.arg)).2.1.trans
    (codes.trans (Plan.full (meaning l j (req false p).2 p.arg)).2.1.symm)
  have seen : signal (predict k i (req true p).2 p.arg) =
      signal (predict l j (req false p).2 p.arg) := by
    funext t
    cases t <;> first | rfl | simp [signal,route,code,count_eq (i:=i) (j:=j) same p]
  dsimp only
  refine ⟨by rw [Plan.path,Plan.path,route],?_,?_⟩
  · unfold Plan.result
    split
    · exact congrArg some code
    · rfl
  · simp only [drawSignals,Plan.log,diagnostic (silent_writes ..),seen]

end SourceShim
