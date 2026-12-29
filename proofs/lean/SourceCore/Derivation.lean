import SourceCore.Grammar

namespace SourceCore
open TypedCore.Loop
open Functional.Wasm (Subject)

/-- An elaborated expression determines its tokens in this fragment.
    The grammar has a single decimal spelling and no parentheses. -/
theorem arithmetic_unique {g k xs e} (a : Arithmetic g k xs e)
    {ys} (b : Arithmetic g k ys e) : xs = ys := by
  induction a generalizing ys <;> cases b <;> first | rfl | congr 2 <;> solve_by_elim

theorem value_unique {g xs e} (a : Value g xs e)
    {ys} (b : Value g ys e) : xs = ys := by
  cases a <;> cases b
  · solve_by_elim [arithmetic_unique]
  · congr 2 <;> solve_by_elim [arithmetic_unique]

private theorem append_eq {l r x y : Tokens} (a : l = x) (b : r = y) :
    l ++ r = x ++ y := by rw [a,b]

theorem statements_unique {g xs e} (a : Statements g xs e)
    {ys} (b : Statements g ys e) : xs = ys := by
  induction a generalizing ys <;> cases b
  all_goals
    repeat' first | rfl | apply append_eq | solve_by_elim [arithmetic_unique,value_unique]

theorem unique_tokens {ts p} (a : Derives ts p) {us} (b : Derives us p) : ts = us := by
  obtain ⟨_,_,rfl,h⟩ := a
  obtain ⟨_,_,rfl,j⟩ := b
  rw [statements_unique h j]

def Source (raw : Bytes) (body : UnitBody) : Prop :=
  raw.length ≤ 4096 ∧ ∃ ts, Spans raw ts ∧ Derives ts body

/-- Both directions for all raw files, including all admitted placements
    of trivia. No assumption that the parser ran or produced this body. -/
theorem sound (s : Subject) (raw : Bytes) :
    acceptsText s raw = true ↔ Source raw (unitFor s) := by
  rw [accepts_iff]
  constructor
  · rintro ⟨cap,h⟩
    exact ⟨cap,_,h,derives s⟩
  · rintro ⟨cap,ts,h,k⟩
    rw [unique_tokens k (derives s)] at h
    exact ⟨cap,h⟩

theorem elaborated {s raw} (h : Source raw (unitFor s)) :
    elaborate raw = some (unitFor s) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ((sound ..).mpr h)).2

def Available (g : Scope) (v : Locals) : Prop :=
  (g.index = true → v.index ≠ none) ∧ (g.byte = true → v.byte ≠ none)

/-- A source arithmetic expression in scope cannot consult an unbound
    local. Loads carry an additional memory obligation in the typed proof. -/
theorem resolved {g k ts e v} (term : Arithmetic g k ts e) (available : Available g v)
    (xs : Array UInt8) : ∃ w, Expr.eval xs v e = some w := by
  induction term with
  | ptr | len | lit => exact ⟨_,rfl⟩
  | index live => exact Option.ne_none_iff_exists'.mp (available.1 live)
  | byte live => exact Option.ne_none_iff_exists'.mp (available.2 live)
  | plus _ _ a b | times _ _ _ a b =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    simp [Expr.eval,hx,hy]

end SourceCore
