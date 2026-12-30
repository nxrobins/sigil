import SourceShim.Selection

namespace SourceShim
open HostSources

/-- Duration conversion executes only when duration_since succeeds. -/
def timePlan (g : Grants) (w : Wall) : Route × Int64 :=
  match selected g.time with
  | .denied => (.deniedTime,-403)
  | .fixed x => (.fixedTime,x)
  | .live => match w with
    | none => (.preEpoch,0)
    | some ms => (.elapsedTime,Int64.ofNat ms)

def ticking (d : Route × Int64) (w : Wall) : Tag → List Tick
  | .entry => [.enter (test d.1 .allowed)]
  | .sample => [.request]
  | .elapsed => [.observed w]
  | .exitSite => [.exit d.2]
  | _ => []

def timeLog (g w) (vs : List Visit) :=
  (tags vs).flatMap (ticking (timePlan g w) w)

def timePath (g w) := visits (timePlan g w).1

theorem time_meaning (g w) :
    (timePlan g w).1.clock = true ∧
    (⟨timeLog g w (timePath g w),(timePlan g w).2⟩ : Reading) = clock g w := by
  simp only [timeLog,timePath,(executes _).2,timePlan,precedence,clock]
  cases choose g.time <;> cases w <;> exact ⟨rfl,rfl⟩

def timeAt (g : Grants) (w : Wall) (vs : List Visit) : Option Int64 :=
  if Tag.returned ∈ tags vs then some (timePlan g w).2 else none

theorem time_prefix {g w vs} (sub : vs <+: timePath g w) :
    timeLog g w vs <+: (clock g w).log ∧
    timeAt g w vs = if vs = timePath g w then some (clock g w).raw else none := by
  rw [←(time_meaning g w).2]
  constructor
  · obtain ⟨rest,e⟩ := sub
    change timeLog g w vs <+: timeLog g w (timePath g w)
    rw [←e]
    simp [timeLog,tags]
  · simp only [timeAt,terminal sub,timePath]

/-- An exit observation can already have disclosed the time while
    the wrapper has not returned to the guest. -/
theorem before_return (g w) :
    timeLog g w (timePath g w).dropLast = (clock g w).log ∧
    timeAt g w (timePath g w).dropLast = none := by
  rw [←(time_meaning g w).2]
  unfold timeAt timeLog timePath
  simp only [timePlan,precedence]
  cases choose g.time <;> cases w <;> exact ⟨rfl,rfl⟩

def timeReading (program : Graph) (g : Grants) (w : Wall) (fuel : Nat) : Option Reading := do
  let vs ← walk program (timePlan g w).1 fuel
  return ⟨timeLog g w vs,← timeAt g w vs⟩

theorem time_exact (g w n) :
    timeReading graph g w n =
      if (timePath g w).length ≤ n then some (clock g w) else none := by
  have seen := (time_prefix (g:=g) (w:=w) (List.prefix_refl _)).2
  rw [if_pos rfl] at seen
  have log := congrArg Reading.log (time_meaning g w).2
  change timeLog g w (timePath g w) = (clock g w).log at log
  unfold timePath at seen log ⊢
  simp only [timeReading,budget,Option.bind_eq_bind]
  split
  · simp [seen,log]
  · rfl

end SourceShim
