import ReadDisclosure.Signals

namespace ReadDisclosure
open CsvRead

/-- Normal edges after Func::call for the one-i64-result guest. The fuel
    route requires the explicit cooperative exhaustion flag. Other engine
    errors and failures while copying a validated response are out of scope. -/
inductive Route where
  | budget | error | empty | copy
  deriving DecidableEq, Repr

def Route.blocks : Route → List Nat
  | .budget => [79,80,82,83,137,138,139,140,141,142,143,144,145]
  | .error => [79,81,89,90,91,93,94,97,98,99,100,101,102,103,104,138,139,140,141,142,143,144,145]
  | .empty => [79,81,89,90,91,93,94,97,98,105,106,107,108,138,139,140,141,142,143,144,145]
  | .copy => [79,81,89,90,91,93,94,97,98,105,106,109,111,113,114,115,116,117,119,
      122,123,124,125,126,127,128,131,132,133,134,135,136,145]

def routes := [Route.budget,.error,.empty,.copy].map Route.blocks

def route : Stop → Route
  | .exhausted => .budget
  | .result v => if v < 0 then .error else if v.toNat % word = 0 then .empty else .copy

theorem covered (s) : (route s).blocks ∈ routes := by cases route s <;> decide

/-- Public projection of a normal return. The budget flag comes from
    Stop.exhausted. A zero remaining balance alone never selects it. -/
def post (m : Memory) (b : Nat) (o : Observation) : Option Output := do
  match o.stop with
  | .exhausted => return fuel b
  | .result v =>
    if v < 0 then return trap (-v).toNat
    let n := v.toNat % word
    let p := v.toNat / word
    let charge := b - (b - o.spent)
    if n = 0 then return .ok [] charge
    guard (n ≤ fileLimit ∧ p+n ≤ memoryLimit)
    return .ok (← copyOut m p n) charge

def interpret (spent : Nat) : Outcome → Output
  | .ok xs => .ok xs spent
  | .fuel => fuel spent
  | .hostError code => trap code

theorem return_value (m b o) (limit : o.spent ≤ b)
    (flag : o.stop = .exhausted → o.spent = b) :
    post m b o = (extract m o.stop).map (interpret o.spent) := by
  have charge : b - (b - o.spent) = o.spent := by omega
  cases stop : o.stop with
  | exhausted => simp [post,stop,extract,interpret,flag stop]
  | result v =>
    simp only [post,stop,extract,charge]
    split
    · rfl
    split
    · rfl
    by_cases ok : v.toNat % word ≤ fileLimit ∧ v.toNat / word + v.toNat % word ≤ memoryLimit
    · cases copyOut m (v.toNat / word) (v.toNat % word) <;>
        simp [guard,ok,interpret]
    · simp [guard,ok]; rfl

def resultOf : Report → Option Output
  | .refused => none
  | .ran _ o y => some (interpret o.spent y)

theorem prediction (b h) :
    resultOf (describe .csv b h) = some (render (summarize b h.result)) := by
  unfold describe
  cases h.result with
  | error e => simp [summarize,render,codes,resultOf,interpret]
  | data p xs =>
    simp only [summarize,physical_line]
    split
    next ok => simp [resultOf,expected,interpret,render,Nat.min_eq_left (by omega : xs.length+1 ≤ b)]
    next no => simp [resultOf,expected,interpret,render,Nat.min_eq_right (by omega : b ≤ xs.length+1)]

theorem bounded {b h hist o y} (eq : describe .csv b h = .ran hist o y) :
    o.spent ≤ b ∧ (o.stop = .exhausted → o.spent = b) := by
  unfold describe at eq
  cases rhs : h.result <;> rw [rhs] at eq
  case error => cases eq; simp
  case data p xs =>
    cases eq
    refine ⟨Nat.min_le_right ..,?_⟩
    simp only [expected]
    split
    · simp
    · intro; omega

theorem post_agrees {r w m b h hist o y}
    (med : mediate r w = some h)
    (ran : invoke .csv r w m b = some (.ran hist o y)) :
    post (store m h.result) b o = some (render (summarize b h.result)) := by
  have same := (total .csv r w m b).symm.trans ran
  rw [med] at same
  have eq : describe .csv b h = .ran hist o y := Option.some.inj same
  obtain ⟨cap,flag⟩ := bounded eq
  rw [return_value _ _ _ cap flag,← prediction,eq]
  simp only [invoke,med,Option.bind_eq_bind] at ran
  cases g : guest .csv (store m h.result) r.input.length h.result.raw b with
  | none => simp [g] at ran
  | some v =>
    cases e : extract (store m h.result) v.stop <;> simp [g,e] at ran
    obtain ⟨_,rfl,rfl⟩ := ran
    rw [e]; rfl

end ReadDisclosure
