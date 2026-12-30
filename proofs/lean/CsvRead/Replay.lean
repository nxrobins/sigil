import CsvRead.Boundary

namespace CsvRead

/-- Offline model entry. Missing evidence or inconsistent initial memory
    returns none. A category refusal precedes even the path copy. A checked
    execution or a modeled refusal never authorizes a live provider. -/
def replay (raw : Image) (r : Request) (w : World) (m : Memory) (b : Nat) :
    Option Report := do
  guard (check raw)
  if !r.category then return .refused
  guard (r.bump ≤ memoryLimit ∧ b < 18446744073709551616)
  let (p,n,_) ← call r.input.length
  let path ← copyOut m p.toNat n.toNat
  guard (path = r.input)
  invoke .csv {r with input := path} w m b

variable {r : Request} {w : World} {m : Memory} {b : Nat} {raw : Image}

theorem exact (same : raw = image .csv) (path : Holds m 1024 r.input)
    (fits : r.bump ≤ memoryLimit) (budget : b < 18446744073709551616) :
    replay raw r w m b = invoke .csv r w m b := by
  have ok := only_original.mpr same
  have copy := copy_prefix path r.input.length (Nat.le_refl _)
  rw [List.take_length] at copy
  cases h : r.category
  · simp [replay,guard,ok,h,invoke,mediate]
  · simp [replay,guard,ok,h,call_args,fits,budget,copy]

theorem consistent {rep} (run : replay raw r w m b = some rep) :
    raw = image .csv ∧ invoke .csv r w m b = some rep := by
  by_cases eq : raw = image .csv
  · refine ⟨eq,?_⟩
    cases h : r.category
    · simp [replay,guard,only_original.mpr eq,h] at run
      simp [invoke,mediate,h,run]
    · simp [replay,guard,only_original.mpr eq,h,call_args] at run
      split at run
      · cases load : copyOut m 1024 r.input.length with
        | none => rw [load] at run; contradiction
        | some path =>
          by_cases p : path = r.input
          · subst path; simpa [load] using run
          · simp [load,p] at run; contradiction
      · contradiction
  · simp [replay,guard,changed eq] at run
    contradiction

theorem payload_iff (stable : Stable w r) (path : Holds m 1024 r.input)
    (fits : r.bump ≤ memoryLimit) (budget : b < 18446744073709551616) (ys) :
    (∃ h obs, replay raw r w m b = some (.ran h obs (.ok ys))) ↔
      raw = image .csv ∧ ∃ xs, Delivered r w xs ∧ xs.length < b ∧ ys = header xs := by
  constructor
  · rintro ⟨h,o,run⟩
    obtain ⟨same,guest⟩ := consistent run
    exact ⟨same,(successful_iff m b _ stable).mp ⟨h,o,guest⟩⟩
  · rintro ⟨same,dom⟩
    rw [exact same path fits budget]
    exact (successful_iff _ _ _ stable).mpr dom

theorem safe_cut (stable : Stable w r) {rep es} (run : replay raw r w m b = some rep)
    (cut : es <+: rep.events) : Safe r w es :=
  authorized_prefix .csv m b stable (consistent run).2 cut

theorem wrong_delimiter (r w m b) : replay (image .comma) r w m b = none := by
  simp [replay,refused_mutant,guard]

end CsvRead
