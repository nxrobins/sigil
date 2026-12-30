import BufferTyped.Machine

namespace BufferTyped
open BufferCore

abbrev Bindings := List (Nat × Nat)
abbrev Symbols := Nat → Option Expr

def Represents (v : Env) (r : Regs) (b : Bindings) : Prop :=
  ∀ z ∈ b, r z.2 = some (v z.1)

def Models (v : Env) (r : Regs) (σ : Symbols) : Prop :=
  ∀ {i e}, σ i = some e → r i = some (e.eval v)

def symbols (b : Bindings) : Symbols := fun i =>
  (b.find? (·.2 == i)).map fun z => .var z.1

theorem seeded {v r b} (h : Represents v r b) : Models v r (symbols b) := by
  intro i e eq
  unfold symbols at eq
  cases found : b.find? (·.2 == i) with
  | none => simp [found] at eq
  | some z =>
    have index := List.find?_some found
    have val := h z (List.mem_of_find?_eq_some found)
    simp only [beq_iff_eq] at index
    simp only [found,Option.map,Option.some.injEq] at eq
    rw [← eq,← index]
    exact val

def install (σ : Symbols) (x : Nat) (e : Expr) : Symbols :=
  fun i => if i = x then some e else σ i

theorem installed {v r σ} (ok : Models v r σ) (x : Nat) (e : Expr) :
    Models v (put r x (e.eval v)) (install σ x e) := by
  intro i u eq
  unfold install at eq
  by_cases h : i = x
  · simp [h] at eq
    simp [put,h,eq]
  · simp only [if_neg h] at eq
    simpa [put,h] using ok eq

def scalar (σ : Symbols) : Op → Option Symbols
  | .lit x w => some (install σ x (.lit w))
  | .copy x y => (σ y).map (install σ x)
  | .bin o x y z => do
      let l ← σ y
      let r ← σ z
      return install σ x (.bin o l r)
  | _ => none

theorem scalar_sound {v r σ τ op} (ok : Models v r σ) (h : scalar σ op = some τ)
    (w : World) (k : Nat) :
    ∃ r', exec ⟨.live k,r,w⟩ op = ⟨.live k,r',w⟩ ∧ Models v r' τ := by
  cases op with
  | lit x u =>
    simp only [scalar,Option.some.injEq] at h
    subst τ
    exact ⟨_,rfl,installed ok x (.lit u)⟩
  | copy x y =>
    cases e : σ y with
    | none => simp [scalar,e] at h
    | some a =>
      simp [scalar,e] at h
      subst τ
      refine ⟨_,?_,installed ok x a⟩
      simp [exec,ok e,assign]
  | bin o x y z =>
    cases a : σ y <;> cases b : σ z <;> simp [scalar,a,b] at h
    subst τ
    refine ⟨_,?_,installed ok x (.bin o _ _)⟩
    simp [exec,ok a,ok b,assign,Expr.eval]
  | _ => simp [scalar] at h

theorem scalars_sound {v r σ τ ops} (ok : Models v r σ)
    (h : List.foldlM scalar σ ops = some τ) (w : World) (k : Nat) :
    ∃ r', ops.foldl exec ⟨.live k,r,w⟩ = ⟨.live k,r',w⟩ ∧ Models v r' τ := by
  induction ops generalizing σ r with
  | nil =>
    simp at h
    subst τ
    exact ⟨_,rfl,ok⟩
  | cons a l ih =>
    cases e : scalar σ a with
    | none => simp [List.foldlM_cons,e] at h
    | some ρ =>
      simp [List.foldlM_cons,e] at h
      obtain ⟨r',he,m⟩ := scalar_sound ok e w k
      rw [List.foldl_cons,he]
      exact ih m h

def carries (σ : Symbols) (b : Bindings) : Bool :=
  b.all fun z => decide (σ z.2 = some (.var z.1))

theorem kept {σ v r b} (m : Models v r σ) (h : carries σ b = true) :
    Represents v r b := by
  simp only [carries,List.all_eq_true,decide_eq_true_eq] at h
  exact fun z hz => m (h z hz)

def without (b : Bindings) (x : Nat) := b.filter (·.1 != x)

def replace (b : Bindings) (x i : Nat) := (x,i) :: without b x

theorem rebind {b x v r i u} (old : Represents v r (without b x))
    (new : r i = some u) : Represents (set v x u) r (replace b x i) := by
  intro z hz
  rcases List.mem_cons.mp hz with eq|mem
  · subst z
    simpa [set] using new
  · have neq := (List.mem_filter.mp mem).2
    simp at neq
    simpa [set,neq] using old z mem

def preserves (b : Bindings) (x i : Nat) (σ : Symbols) :=
  carries σ (without b x) && (without b x).all (·.2 != i)

theorem bind_result {b x v r i σ} (ok : Models v r σ) (h : preserves b x i σ = true)
    (u : Word) : Represents (set v x u) (put r i u) (replace b x i) := by
  obtain ⟨keep,free⟩ := Bool.and_eq_true_iff.mp h
  apply rebind _ (by simp [put])
  intro z hz
  have neq := List.all_eq_true.mp free z hz
  simp at neq
  simpa [put,neq] using kept ok keep z hz

end BufferTyped
