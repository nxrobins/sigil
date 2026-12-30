import SolverHost.Image

namespace SolverHost.CNF

abbrev Atom := List Bool
abbrev Env := Atom → Bool

local instance : DecidableEq Atom := fun x y => decidable_of_iff (x == y) beq_iff_eq

structure Literal where
  atom : Atom
  positive : Bool
  deriving DecidableEq, Repr

abbrev Clause := List Literal
abbrev Formula := List Clause

def Holds (ρ : Env) (c : Clause) := ∃ l ∈ c, ρ l.atom = l.positive
def Models (ρ : Env) (q : Formula) := ∀ c ∈ q, Holds ρ c
def Satisfiable (q : Formula) := ∃ ρ, Models ρ q

def test (ρ : Env) (q : Formula) :=
  q.all fun c => c.any fun l => ρ l.atom == l.positive

theorem tested {ρ q} : test ρ q = true ↔ Models ρ q := by
  simp [test,Models,Holds]

def assign (trues : List Atom) : Env := fun v => decide (v ∈ trues)

def variables (q : Formula) := (q.flatMap fun c => c.map Literal.atom).eraseDups

theorem declared {c : Clause} {q : Formula} {l : Literal} (hc : c ∈ q) (hl : l ∈ c) :
    l.atom ∈ variables q :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)

theorem witness {q} : (∃ trues, test (assign trues) q = true) ↔ Satisfiable q := by
  constructor
  · rintro ⟨trues,ok⟩
    exact ⟨assign trues,tested.mp ok⟩
  · rintro ⟨ρ,h⟩
    refine ⟨(variables q).filter ρ,tested.mpr ?_⟩
    intro c hc
    obtain ⟨l,hl,valid⟩ := h c hc
    exact ⟨l,hl,by simp [assign,List.mem_filter,declared hc hl,valid]⟩

/-- Both parents must exist. The first must contain the positive pivot
    and the second the negative one. Newest clauses have the lowest index. -/
structure Step where
  left : Nat
  right : Nat
  pivot : Atom
  deriving Repr

def resolve (a : Atom) (c d : Clause) : Clause :=
  (c.filter (fun l => decide (l ≠ ⟨a,true⟩)) ++
   d.filter (fun l => decide (l ≠ ⟨a,false⟩))).eraseDups

def applyStep (q : Formula) (s : Step) : Option Clause := do
  let some c := q[s.left]? | none
  let some d := q[s.right]? | none
  if Literal.mk s.pivot true ∈ c ∧ Literal.mk s.pivot false ∈ d then
    return resolve s.pivot c d
  else none

theorem consequence {ρ : Env} {c d : Clause} (a : Atom)
    (left : Holds ρ c) (right : Holds ρ d) : Holds ρ (resolve a c d) := by
  cases e : ρ a with
  | false =>
    obtain ⟨l,m,h⟩ := left
    have different : l ≠ ⟨a,true⟩ := by rintro rfl; simp [e] at h
    exact ⟨l,List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_filter.mpr
      ⟨m,decide_eq_true different⟩)),h⟩
  | true =>
    obtain ⟨l,m,h⟩ := right
    have different : l ≠ ⟨a,false⟩ := by rintro rfl; simp [e] at h
    exact ⟨l,List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_filter.mpr
      ⟨m,decide_eq_true different⟩)),h⟩

end SolverHost.CNF
