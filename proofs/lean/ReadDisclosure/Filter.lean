import ReadDisclosure.Contract

namespace ReadDisclosure

/-- A callsite may be filtered even in a binary built with tracing.
    The final Boolean covers the macro's enabled test, including its
    cached interest. Other subscribers and downstream effects are external. -/
structure Filter where
  compiled : Bool
  level : Bool
  current : Bool
  interested : Bool
  enabled : Bool
  deriving DecidableEq, Repr

def Filter.mode (x : Filter) :=
  if !x.compiled then Mode.disabled
  else if x.level && x.current && x.interested && x.enabled then .enabled
  else .filtered

def Filter.visit (x : Filter) : List Nat :=
  if !x.compiled then [0]
  else
    let skip := [6,12,18]
    let run := if x.enabled then [13,14,15,16,17,18] else [18]
    [0,1] ++ (if !x.level then skip
      else [2,3,4] ++ (if !x.current then skip
        else [5,7,8] ++ (if !x.interested then [9,12,18] else [10,11,12] ++ run)))

def Filter.dispatch (x : Filter) (hs : List Hook) :=
  hs.filterMap fun h => if 17 ∈ x.visit then some (record h) else none

theorem paths (x : Filter) : x.visit ∈ hookPaths ∧
    (17 ∈ x.visit ↔ x.mode = .enabled) := by
  rcases x with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

theorem implementation (x : Filter) (hs) : x.dispatch hs = listen x.mode hs := by
  induction hs with
  | nil => simp [Filter.dispatch,listen]
  | cons h t ih =>
    unfold Filter.dispatch at *
    rw [List.filterMap_cons,ih]
    by_cases on : 17 ∈ x.visit
    · simp [on,listen,(paths x).2.mp on]
    · simp [on,listen,mt (paths x).2.mpr on]

theorem selected {p i v} (ok : Valid p i v) (x : Filter) :
    x.visit ∈ p.trace ∧ check p i x.mode =
      some ⟨render (i.signal v),x.dispatch (ReadRuntime.hooks (i.exit v).journal)⟩ := by
  refine ⟨by rw [exact.mp ok.pass]; exact (paths x).1,?_⟩
  rw [emitted ok,implementation]
  unfold view Input.signal Input.exit
  rw [ReadDisclosure.actual_hooks _ _ i.budget]

end ReadDisclosure
