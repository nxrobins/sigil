import SourceShim.Session
import HostSources.Coupling

namespace SourceShim
open HostSources
open HostSources.Coupling

structure Filter where
  compiled : Bool
  entry : Bool
  exit : Bool
  deriving Repr, DecidableEq

def Filter.keep (h : Filter) : Trace → Bool
  | .entry _ => h.compiled && h.entry
  | .exit _ _ => h.compiled && h.exit

def ticks : Tick → Option Trace
  | .enter b => some (.entry b)
  | .exit c => some (.exit c.toInt 0)
  | _ => none

def clockSignals (h : Filter) (j : List Tick) :=
  ((j.filterMap ticks).filter h.keep).map ("time_now",·)

def drawSignals (h : Filter) (j : List Action) :=
  ((j.filterMap visible).filter h.keep).map ("random_bytes",·)

theorem clock_signals (g w h) :
    clockSignals h (timeLog g w (timePath g w)) =
    ([Trace.entry (test (timePlan g w).1 .allowed),.exit (clock g w).raw.toInt 0].filter h.keep).map
      ("time_now",·) := by
  rw [show timeLog g w (timePath g w) = (clock g w).log from congrArg Reading.log (time_meaning g w).2]
  simp only [timePlan,precedence,clock]
  cases choose g.time <;> cases w <;> rfl

theorem equality_of_routes {k l i j} (same : kind k = kind l)
    (eq : shape i = shape j) (p : Pair) :
    (predict k i (req true p).2 p.arg).route = (predict l j (req false p).2 p.arg).route := by
  cases k <;> cases l <;> simp only [kind,reduceCtorEq] at same
  all_goals try contradiction
  · rfl
  · simp only [predict,reduceCtorEq,if_false]
    split
    · rfl
    split
    · rfl
    simp only [generate,offered,req]
    rcases p with ⟨a,x,y,h,r⟩
    cases h with
    | same_failure => rfl
    | same_size xs ys len =>
      simp only [Bool.false_eq_true,if_false,if_true,len]
      split
      · exact congrArg (dispatch false) (same_stop eq len r)
      · rfl
  · simp only [predict,reduceCtorEq,if_false]
    split
    · rfl
    split
    · rfl
    simp only [generate,placed,consumed,req]
    exact congrArg (dispatch true) (same_stop eq (by rw [exact_length,exact_length]) _)

def observation (k : Generator) (i : KeyValue.Input) (h : Filter) :
    List Request → List (List Visit × Int × List (String × Trace))
  | [] => []
  | (a,s) :: more =>
    let d := predict k i s a
    (d.path,d.code,drawSignals h (d.log d.path)) :: observation d.next d.after h more

/-- For completed runs under a prescribed call sequence, replacing source and memory
    contents cannot change control paths, raw results or instrumentation.
    The next request may be reached after an unsuccessful delivery. -/
theorem coupled {k l i j} (same : kind k = kind l) (eq : shape i = shape j)
    (h) (ps : List Pair) :
    observation k i h (ps.map (req true)) = observation l j h (ps.map (req false)) := by
  induction ps generalizing k l i j with
  | nil => rfl
  | cons p ps ih =>
    have left := Plan.full (meaning k i (req true p).2 p.arg)
    have right := Plan.full (meaning l j (req false p).2 p.arg)
    have now := one_call same eq p
    have logs := congrArg (fun v : MetaView => v.1) now
    have codes := congrArg (fun v : MetaView => v.2.1) now
    have shapeEq := congrArg (fun v : MetaView => v.2.2) now
    have paths := congrArg visits (equality_of_routes same eq p)
    simp only [List.map_cons,observation,show (req true p).1 = p.arg from rfl,
      show (req false p).1 = p.arg from rfl]
    congr 1
    · rw [left.1,right.1,left.2.1,right.2.1]
      exact Prod.ext paths
        (Prod.ext codes (congrArg (drawSignals h) logs))
    · rw [left.2.2.1,right.2.2.1,left.2.2.2,right.2.2.2]
      exact ih (by rw [preserved,preserved,same]) shapeEq

end SourceShim
