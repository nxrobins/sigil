import SolverHost.Logic

namespace SolverHost.CNF

def derive (q : Formula) : List Step → Option Formula
  | [] => some q
  | s::rest => match applyStep q s with
    | none => none
    | some c => derive (c::q) rest

theorem derived {ρ q s c} (model : Models ρ q) (ok : applyStep q s = some c) :
    Models ρ (c::q) := by
  have hc : Holds ρ c := by
    unfold applyStep at ok
    (repeat' split at ok) <;> cases ok
    exact consequence _ (model _ (List.mem_of_getElem? (by assumption)))
      (model _ (List.mem_of_getElem? (by assumption)))
  intro d hd
  rcases List.mem_cons.mp hd with h|h
  · exact h.symm ▸ hc
  · exact model d h

theorem preserves {ρ q proof out} (model : Models ρ q) (ok : derive q proof = some out) :
    Models ρ out := by
  induction proof generalizing q with
  | nil => simp [derive] at ok; exact ok ▸ model
  | cons s rest ih =>
    rw [derive] at ok
    split at ok
    · contradiction
    · exact ih (derived model (by assumption)) ok

def refutes (q : Formula) (steps : List Step) : Bool :=
  match derive q steps with
  | none => false
  | some out => out.any List.isEmpty

theorem refuted {q steps} (ok : refutes q steps = true) : ¬ Satisfiable q := by
  rintro ⟨ρ,h⟩
  unfold refutes at ok
  split at ok
  · contradiction
  next out eq =>
    have m := preserves h eq
    obtain ⟨c,hc,e⟩ := List.any_eq_true.mp ok
    have empty := m c hc
    simp [Holds,List.isEmpty_iff.mp e] at empty

inductive Certificate where
  | model (trues : List Atom)
  | contradiction (steps : List Step)
  deriving Repr

def accepts (q : Formula) (code : Int) : Certificate → Bool
  | .model trues => code == 1 && test (assign trues) q
  | .contradiction proof => code == 0 && refutes q proof

theorem sound {q code cert} (h : accepts q code cert = true) :
    (code = 1 ∧ Satisfiable q) ∨ (code = 0 ∧ ¬ Satisfiable q) := by
  cases cert with
  | model bs =>
    simp [accepts] at h
    exact .inl ⟨h.1,witness.mp ⟨bs,h.2⟩⟩
  | contradiction ss =>
    simp [accepts] at h
    exact .inr ⟨h.1,refuted h.2⟩

theorem consistent {q a b c d} (x : accepts q a c = true) (y : accepts q b d = true) :
    a = b := by
  rcases sound x with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases sound y with ⟨rfl,k⟩|⟨rfl,k⟩ <;>
    first | rfl | contradiction

end SolverHost.CNF
