namespace HostSources

/-- An entry is either a deterministic value or a live source. The two
    lists in Grants are the immutable snapshot for one execution. -/
inductive Mode (α : Type) where
  | denied | live | fixed (v : α)
  deriving DecidableEq, Repr

structure Grants where
  time : List (Option Int64) := []
  random : List (Option UInt64) := []
  net : Nat := 0
  fs : Nat := 0
  fsWrite : Nat := 0
  kv : Nat := 0
  kvWrite : Nat := 0
  z3 : Nat := 0
  secret : Nat := 0
  deriving Repr

def sizes (g : Grants) :=
  [g.net,g.fs,g.fsWrite,g.kv,g.kvWrite,g.time.length,g.random.length,g.z3,g.secret]

def valid (g : Grants) :=
  (sizes g).all (· ≤ 256) && !(g.random.contains (some 0))

theorem admissible {g} :
    valid g = true ↔ (∀ n ∈ sizes g, n ≤ 256) ∧ some 0 ∉ g.random := by
  simp [valid,List.all_eq_true]

theorem later_zero {g : Grants} {a b} (h : g.random = a ++ some 0 :: b) : valid g = false := by
  simp [valid,h]

variable {α : Type}

def choose : List (Option α) → Mode α
  | [] => .denied
  | some v :: _ => .fixed v
  | none :: rest =>
    match choose rest with
    | .fixed x => .fixed x
    | _ => .live

theorem none_iff (xs : List (Option α)) : choose xs = .denied ↔ xs = [] := by
  cases xs with
  | nil => simp [choose]
  | cons x xs =>
    cases x with
    | some v => simp [choose]
    | none => cases e : choose xs <;> simp [choose,e]

theorem first_fixed (xs : List (Option α)) (x : α) :
    choose xs = .fixed x ↔
      ∃ k tail, xs = List.replicate k none ++ some x :: tail := by
  induction xs with
  | nil =>
    constructor
    · simp [choose]
    · rintro ⟨k,t,h⟩
      cases k <;> simp [List.replicate_succ] at h
  | cons hd xs ih =>
    cases hd with
    | some y =>
      constructor
      · simp only [choose,Mode.fixed.injEq]
        rintro rfl
        exact ⟨0,xs,rfl⟩
      · rintro ⟨k,t,h⟩
        cases k <;> simp [List.replicate_succ] at h
        rw [h.1]; rfl
    | none =>
      have step : choose (none :: xs) = .fixed x ↔ choose xs = .fixed x := by
        cases e : choose xs <;> simp [choose,e]
      rw [step,ih]
      constructor
      · rintro ⟨k,t,rfl⟩
        exact ⟨k+1,t,by simp [List.replicate_succ]⟩
      · rintro ⟨k,t,h⟩
        cases k with
        | zero => simp at h
        | succ k => exact ⟨k,t,by simpa [List.replicate_succ] using h⟩

theorem live_iff (xs : List (Option α)) : choose xs = .live ↔
    xs ≠ [] ∧ ∀ x ∈ xs, x = none := by
  induction xs with
  | nil => simp [choose]
  | cons hd xs ih =>
    cases hd with
    | some x => simp [choose]
    | none =>
      by_cases e : xs = []
      · subst xs; simp [choose]
      have h := mt (none_iff xs).mp e
      cases g : choose xs <;> simp_all [choose]
      exact ih

theorem initial_nonzero {g x} (ok : valid g = true)
    (picked : choose g.random = .fixed x) : x ≠ 0 := by
  obtain ⟨k,t,eq⟩ := (first_fixed ..).mp picked
  rintro rfl
  exact (admissible.mp ok).2 (by simp [eq])

end HostSources
