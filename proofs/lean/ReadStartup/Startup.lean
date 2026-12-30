import ReadStartup.Placement

namespace ReadStartup
open CsvRead ReadRuntime ReadHelpers

inductive Gate where
  | engine | sigil | ffi | grants | fuel | instantiate | memory | global
  | length | convert | allocate | write | entry
  deriving Repr, DecidableEq

structure Branch where
  test : Gate
  body : List Nat
  failure : List Nat
  deriving Repr, DecidableEq

/-- Normal blocks, stopping at the first residual or Func::call. Each
    failure column includes the normal drop chain up to return. -/
def program : List Branch :=
  let exit := [142,143,144,145]
  let release := 141 :: exit
  [⟨.engine,[0,1,2],[5,145]⟩,
   ⟨.sigil,[4,6,7,8],[10,156] ++ exit⟩,
   ⟨.ffi,[9,11,12],[14,157] ++ exit⟩,
   ⟨.grants,[13,15,16,17],[19,158] ++ exit⟩,
   ⟨.fuel,[18,20,21,22,23,24,25],[27,159] ++ release⟩,
   ⟨.instantiate,[26,28,29,30],[32,160] ++ release⟩,
   ⟨.memory,[31,33,34,35,36],[38,161] ++ release⟩,
   ⟨.global,[37,39,40,41,42],[44,162] ++ release⟩,
   ⟨.length,[43],[45,46] ++ release⟩,
   ⟨.convert,[47,48,49,50],[52,163] ++ release⟩,
   ⟨.allocate,[51,53,54,55,56],[58,164] ++ release⟩,
   ⟨.write,[57,59,60,61],[63,165] ++ release⟩,
   ⟨.entry,[62,64,65,66],[68,166] ++ release⟩]

def entryBlocks := [67,69,70,71,72,73,74,75,76,77,78]

structure Config where
  engine : Bool := true
  sigil : Bool := true
  ffi : Bool := true
  fuel : Bool := true
  instantiate : Bool := true
  memory : Bool := true
  global : Bool := true
  entry : Bool := true
  writes : Writes := {}
  deriving DecidableEq, Repr

/-- Other grant lists are empty in this profile. Every fs entry, including
    duplicates, is counted. No membership decision is made here. -/
def test (c : Config) (roots n : Nat) : Gate → Bool
  | .engine => c.engine
  | .sigil => c.sigil
  | .ffi => c.ffi
  | .grants => decide (roots ≤ 256)
  | .fuel => c.fuel
  | .instantiate => c.instantiate
  | .memory => c.memory
  | .global => c.global
  | .length => decide (n ≤ memoryLimit)
  | .convert => decide (n < word)
  | .allocate => (reserve c.writes n).status != .unavailable
  | .write => (reserve c.writes n).status == .written
  | .entry => c.entry

structure Trip where
  failed : Option Gate
  blocks : List Nat
  deriving DecidableEq, Repr

def walk (f : Gate → Bool) : List Branch → Trip
  | [] => ⟨none,entryBlocks⟩
  | t :: ts =>
    if f t.test then
      let o := walk f ts
      ⟨o.failed,t.body ++ o.blocks⟩
    else ⟨some t.test,t.body ++ t.failure⟩

def startup (c : Config) (r : Request) := walk (test c r.roots.length r.input.length) program

theorem passes (f ts) : (walk f ts).failed = none ↔ ∀ t ∈ ts, f t.test = true := by
  induction ts with
  | nil => simp [walk]
  | cons t ts ih =>
    cases h : f t.test <;> simp [walk,h,ih]

def Ready (c : Config) (r : Request) :=
  c.engine ∧ c.sigil ∧ c.ffi ∧ r.roots.length ≤ 256 ∧ c.fuel ∧ c.instantiate ∧
  c.memory ∧ c.global ∧ Fits c.writes r.input.length ∧ c.entry

theorem iff_ready (c r) : (startup c r).failed = none ↔ Ready c r := by
  unfold startup
  rw [passes]
  simp [program,test,Ready]
  have le : (reserve c.writes r.input.length).status = .written →
      r.input.length ≤ memoryLimit ∧ r.input.length < word := by
    intro eq
    have := ((fits_iff _ _).mp eq).1
    unfold memoryLimit word at *
    omega
  rw [← fits_iff]
  grind

theorem failed (f : Gate → Bool) (ts) {g} (h : (walk f ts).failed = some g) :
    ∃ front b rest, ts = front ++ b :: rest ∧ b.test = g ∧
    (∀ a ∈ front, f a.test = true) ∧ f g = false ∧
    (walk f ts).blocks = front.flatMap Branch.body ++ b.body ++ b.failure := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    cases eq : f t.test with
    | false =>
      simp [walk,eq] at h
      subst g
      exact ⟨[],t,ts,rfl,rfl,by simp,eq,by simp [walk,eq]⟩
    | true =>
      simp only [walk,eq,if_true] at h
      obtain ⟨front,b,rest,l,k,good,bad,blocks⟩ := ih h
      exact ⟨t::front,b,rest,by rw [l]; rfl,k,by simpa [eq],bad,
        by simp [walk,eq,blocks]⟩

theorem visited (f : Gate → Bool) ts (h : (walk f ts).failed = none) :
    (walk f ts).blocks = ts.flatMap Branch.body ++ entryBlocks := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases eq : f t.test <;> simp [walk,eq] at h
    simp [walk,eq,ih h]

end ReadStartup
