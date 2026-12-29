import ReadHelpers.Content
import ReadHelpers.Delivery
import ReadRuntime.Claims

namespace ReadHelpers
open CsvRead ReadRuntime

/-- The conversion of a host slice length to u32 requires a proof about
    the vector reaching the output instruction. Unbounded vectors are
    allowed before measurement, and can reach the error arm. -/
def Ready (pc : Nat) : Live → Prop
  | .sized xs n => xs.length = n
  | .bytes xs => pc = 59 ∨ pc = 60 → xs.length ≤ fileLimit
  | _ => True

def connects (pc : Nat) : Block → Bool
  | .toVector k => k == 56
  | .testLength _ k => k == 58
  | .asSlice _ => pc == 59
  | .output _ => pc == 60
  | _ => true

theorem connected {pc op} (found : code pc = some op) : connects pc op = true := by
  unfold code at found
  split at found <;> cases found <;> rfl

variable {h : Host} {r : Request} {m : Memory} {arg : Except Issue String}

theorem preserved {pc op values next result actions}
    (found : code pc = some op) (good : Ready pc values)
    (jump : step h r arg op values = .jump next result actions) : Ready next result := by
  have link := connected found
  unfold step at jump
  split at jump <;> cases jump <;> try trivial
  all_goals simp [connects,Ready] at link good ⊢
  all_goals try omega
  split <;> omega

def refinedStep (h : Host) (r : Request) (arg : Except Issue String) : Block → Live → Step
  | .output k, .bytes xs =>
    match Output.output h.arena r.bump xs with
    | some (v,actions) => .jump k (.answer v false) actions
    | none => .invalid
  | op,values => step h r arg op values

theorem replaced {pc op values} (found : code pc = some op) (good : Ready pc values)
    (pos : Placed h.arena r m) :
    refinedStep h r arg op values = step h r arg op values := by
  unfold refinedStep
  split
  next k xs =>
    have atOutput := connected found
    simp [connects] at atOutput
    have limit := good (Or.inr atOutput)
    have hp : r.bump < word := by
      have := pos.fits
      unfold word memoryLimit at *
      omega
    have hn : xs.length < word := by unfold word fileLimit at *; omega
    rw [Output.refines hp hn]
    rfl
  · rfl

def loop (h : Host) (r : Request) (arg : Except Issue String) :
    Nat → Nat → Live → Journal → List Nat → Option Run
  | 0,_,_,_,_ => none
  | k+1,pc,values,j,seen =>
    match code pc with
    | none => none
    | some op =>
      match refinedStep h r arg op values with
      | .invalid => none
      | .halt v => some ⟨seen ++ [pc],emit j v⟩
      | .jump next l actions => loop h r arg k next l (j ++ actions) (seen ++ [pc])

theorem simulation {pc values} (good : Ready pc values) (pos : Placed h.arena r m)
    (k j seen) :
    loop h r arg k pc values j seen = walk code h r arg k pc values j seen := by
  induction k generalizing pc values j seen with
  | zero => rfl
  | succ k ih =>
    rw [loop,walk]
    cases found : code pc with
    | none => rfl
    | some op =>
      simp only [replaced found good pos]
      cases jump : step h r arg op values with
      | invalid | halt => rfl
      | jump a b c => exact ih (preserved found good jump) _ _

def runHost (h : Host) (r : Request) (m : Memory) (steps := 24) : Option Run := do
  let arg ← Input.argument m h.arena.size 1024 r.input.length
  loop h r arg steps 0 .start [.exports] []

theorem same_host (pos : Placed h.arena r m) (steps) :
    runHost h r m steps = machine h r m steps := by
  have le := pos.fits
  unfold Request.bump memoryLimit at le
  rw [runHost,Input.refines (by unfold Input.Signed; decide)
    (by unfold Input.Signed; omega),Option.bind_eq_bind,Option.bind_some]
  exact simulation (by trivial) pos _ _ _

end ReadHelpers
