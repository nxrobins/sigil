import SolverHost.Wire

namespace SolverHost.CNF

theorem same_literal {a b : Literal} {x y : Bytes}
    (eq : literal a ++ x = literal b ++ y) : a = b ∧ x = y := by
  rcases a with ⟨a,s⟩
  rcases b with ⟨b,t⟩
  cases s <;> cases t <;> simp [literal] at eq
  · obtain ⟨rfl,rfl⟩ := bits_delimited (by decide) (by decide) eq
    exact ⟨rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := bits_delimited (by decide) (by decide) eq
    exact ⟨rfl,rfl⟩

theorem same_body {a b : Clause} {x y : Bytes}
    (eq : a.flatMap literal ++ 41::41::x = b.flatMap literal ++ 41::41::y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using eq
    | cons l ls => cases h : l.positive <;> simp [literal,h] at eq
  | cons l ls ih =>
    cases b with
    | nil => cases h : l.positive <;> simp [literal,h] at eq
    | cons k ks =>
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,List.append_assoc] at eq
      obtain ⟨rfl,h⟩ := same_literal eq
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

theorem same_clauses {a b : Formula} (eq : a.flatMap clause = b.flatMap clause) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c cs => simp [clause] at eq
  | cons c cs ih =>
    cases b with
    | nil => simp [clause] at eq
    | cons d ds =>
      rw [List.flatMap_cons,List.flatMap_cons] at eq
      simp only [clause,List.append_assoc,List.cons_append,List.nil_append,
        List.append_cancel_left_eq] at eq
      obtain ⟨rfl,h⟩ := same_body eq
      exact congrArg (List.cons c) (ih h)

theorem injective {q r : Formula} (eq : wire q = wire r) : q = r := by
  apply same_clauses
  rw [← stripped,← stripped,eq]

theorem same_reply {q r c d a b} (bytes : wire q = wire r)
    (one : accepts q a c = true) (two : accepts r b d = true) : a = b := by
  cases injective bytes
  exact consistent one two

end SolverHost.CNF
