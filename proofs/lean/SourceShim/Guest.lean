import SourceShim.Footprint

namespace SourceShim
open HostSources
open KeyValue (Input Resource)

/-- This narrower comparison starts just after input allocation in
    one of the three compiled guests. The model laws above also cover
    synthetic missing exports and non-page memory shapes. -/
structure Invocation where
  tool : Tool
  grants : Grants
  initial : Input
  length : Nat
  wall : Wall := none
  firstCall : Service := {}
  lastCall : Service := {}

def fit (i : Input) (r : Resource) :=
  i.exports && decide (i.bump ≤ i.memory.length ∧ i.bump < 2147483648 ∧
    i.memory.length % KeyValue.page = 0 ∧ i.memory.length ≤ r.budget ∧
    r.budget ≤ 1073741824)

def Invocation.arg (i : Invocation) := Int32.ofNat i.length

def Invocation.history (i : Invocation) : List Request :=
  if i.tool = .next then [(1,i.firstCall)] else []

def Invocation.prepared (i : Invocation) :=
  valid i.grants && fit i.initial i.lastCall.resource &&
  decide (i.initial.bump = 1024+i.length) &&
  (i.tool != .next ||
    (i.firstCall.resource.budget == i.lastCall.resource.budget &&
    fit (start i.grants i.initial i.history).2 i.lastCall.resource))

theorem ready {i : Invocation} (ok : i.prepared = true) :
    valid i.grants = true ∧ Ready i.initial ∧ i.arg.toInt = i.length ∧
    (i.tool = .next →
      i.firstCall.resource.budget = i.lastCall.resource.budget ∧
      fit (start i.grants i.initial [(1,i.firstCall)]).2 i.lastCall.resource = true) := by
  simp only [Invocation.prepared,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨val,initial⟩,ptr⟩,two⟩ := ok
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at initial
  refine ⟨val,⟨initial.1,initial.2.1,initial.2.2.1⟩,?_,?_⟩
  · have := initial.2.2.1
    exact Int32.toInt_ofNat_of_lt (by omega)
  · intro next
    simpa [next,Invocation.history] using two

def Invocation.run (i : Invocation) (b : Package) :=
  execute b i.tool i.grants i.initial 1024 i.arg i.wall i.firstCall i.lastCall

def Invocation.discard (i : Invocation) :=
  plan i.grants i.initial [] 1 i.firstCall

def Invocation.finalDraw (i : Invocation) :=
  plan i.grants i.initial i.history i.arg i.lastCall

def Plan.complete (d : Plan) := interpret d (sequence d.route)

theorem predicts (i : Invocation) :
    i.discard.complete = draw (choose i.grants.random) i.initial i.firstCall 1 ∧
    i.finalDraw.complete =
      draw (resume (choose i.grants.random) i.initial i.history).1
        (resume (choose i.grants.random) i.initial i.history).2 i.lastCall i.arg :=
  ⟨(after_history ..).2,(after_history ..).2⟩

theorem threaded {i : Invocation} (two : i.tool = .next) :
    i.finalDraw = predict i.discard.complete.next i.discard.complete.after i.lastCall i.arg := by
  rw [Invocation.finalDraw,plan,current,history_eq,(predicts i).1]
  simp only [Invocation.history,two,if_true,resume]

def Invocation.expected (i : Invocation) : Outcome :=
  match i.tool with
  | .clock => .time (expectedStamp (clock i.grants i.wall) i.initial i.lastCall.resource)
  | .draw => .random (answer [] i.finalDraw.complete)
  | .next => .random (answer [i.discard.complete] i.finalDraw.complete)

theorem settled {b i} (ok : linked b = true) (yes : Invocation.prepared i = true) :
    i.run b = some i.expected := by
  obtain ⟨granted,installed,_,_⟩ := ready yes
  rw [Invocation.run,refinement ok,Invocation.expected]
  cases which : i.tool
  · exact exact_clock (checked ok) granted installed ..
  · rw [exact_draw (checked ok) granted,(predicts i).2]
    simp [Invocation.history,which,resume]
  · rw [exact_next (checked ok) granted,(predicts i).2,(predicts i).1]
    simp [Invocation.history,which,resume]

end SourceShim
