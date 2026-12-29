import ReadHelpers.Decode

namespace ReadHelpers.Input
open CsvRead ReadRuntime

def interpret : Value → Option (Except Issue String)
  | .error 400 => some (.error .malformed)
  | .error 413 => some (.error .longPath)
  | .text s => some (.ok s)
  | _ => none

def argument (m size p n) := (execute m size pathLimit p n).bind (fun o => interpret o.state)

theorem refines {m size p n} (hp : Signed p) (hn : Signed n) :
    argument m size p n = some (slice m size p n) := by
  rw [argument,complete hp hn,normal]
  split
  next neg => rw [signed neg]; rfl
  next ok =>
    obtain ⟨ge,low⟩ := not_or.mp ok
    simp only [slice,ge,low,decide_false,Bool.or_self]
    by_cases big : n.toNat > pathLimit
    · simp [big]; rfl
    by_cases room : p.toNat + n.toNat ≤ size
    · simp [big,room,Nat.not_lt.mpr room]
      cases copyOut m p.toNat n.toNat with
      | none => rfl
      | some xs =>
        simp [answer,convert]
        cases String.fromUTF8? (ByteArray.mk xs.toArray) <;> rfl
    · simp [big,room,Nat.lt_of_not_ge room]; rfl

theorem input_ready {a r m} (pos : Placed a r m) :
    argument m a.size 1024 r.input.length = some (textOf r) := by
  have bound := pos.fits
  unfold Request.bump memoryLimit at bound
  rw [refines (by unfold Signed; decide) (by unfold Signed; omega),decode pos]

theorem no_data {m size limit p n} (hp : Signed p) (hn : Signed n)
    (bad : n < 0 ∨ p < 0 ∨ limit < n.toNat) :
    ∃ o, execute m size limit p n = some o ∧ (2,10) ∉ o.blocks ∧
      (2,13) ∉ o.blocks ∧ (0,4) ∉ o.blocks := by
  refine ⟨_,complete hp hn,?_⟩
  unfold normal negative
  split
  · split <;> decide
  next ok =>
    have h : n.toNat > limit := by omega
    rw [if_pos h]
    decide

end ReadHelpers.Input
