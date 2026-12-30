import ReadHelpers.Argument
import ReadRuntime.Inverse

namespace ReadHelpers.Input
open CsvRead

def encoded (s : String) := s.toUTF8.data.toList

theorem encoded_iff (xs : Bytes) (s : String) : convert xs = some s ↔ xs = encoded s := by
  constructor
  · intro h
    unfold convert String.fromUTF8? at h
    split at h
    · cases h
      simp [encoded, String.fromUTF8, String.toUTF8]
    · contradiction
  · rintro rfl
    have h : ByteArray.mk (encoded s).toArray = s.toUTF8 := by simp [encoded]
    unfold convert
    rw [h]
    cases s with | ofByteArray a valid => simp [String.fromUTF8?,String.toUTF8,String.fromUTF8,valid]

variable {m : Memory} {size limit : Nat} {p n : Int}

theorem measured {k len : Nat} {xs : Bytes} (h : copyOut m k len = some xs) :
    xs.length = len := by
  induction len generalizing xs k with
  | zero =>
    simp [copyOut] at h
    simp [h]
  | succ n ih =>
    simp only [copyOut,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v,_,tail,rest,rfl⟩ := h
    simp [ih rest]

theorem text_iff (o : Option Bytes) (s : String) :
    (answer o).state = .text s ↔ o = some (encoded s) := by
  cases o with
  | none => simp [Input.answer]
  | some xs =>
    simp only [Input.answer, Option.some.injEq, ← encoded_iff]
    cases convert xs <;> simp

theorem exact_text (hp : Signed p) (hn : Signed n) (s : String) :
    (∃ path, execute m size limit p n = some ⟨.text s,path⟩) ↔
    0 ≤ n ∧ 0 ≤ p ∧ n.toNat ≤ limit ∧ p.toNat+n.toNat ≤ size ∧
      (encoded s).length = n.toNat ∧ Holds m p.toNat (encoded s) := by
  rw [complete hp hn]
  have eq (st : Done Value) : (∃ path, some st = some ⟨.text s,path⟩) ↔ st.state = .text s := by
    cases st
    simp
  rw [eq,normal]
  split
  · simp; omega
  next pos =>
    split
    · simp; omega
    next small =>
      rw [text_iff]
      split
      · constructor
        · intro h
          exact ⟨by omega,by omega,by omega,by omega,measured h,ReadRuntime.loaded h⟩
        · rintro ⟨_,_,_,_,len,h⟩
          rw [←len,copy_prefix h _ (Nat.le_refl _),List.take_length]
      · simp; omega

theorem outside {a b : Memory} {k len : Nat}
    (same : ∀ i < len, a (k+i)= b (k+i)) : copyOut a k len = copyOut b k len := by
  induction len generalizing k with
  | zero => rfl
  | succ n ih =>
    have here : a k = b k := by simpa using same 0 (by omega)
    have rest := ih (k:=k+1) (fun i less => by
      rw [show k+1+i=k+(i+1) by omega]; exact same _ (by omega))
    simp only [copyOut,here,rest]

theorem same_input (hp : Signed p) (hn : Signed n) {a b : Memory}
    (same : ∀ i < n.toNat, a (p.toNat+i)= b (p.toNat+i)) (fuel : Nat) :
    execute a size limit p n fuel = execute b size limit p n fuel := by
  rw [threshold hp hn,threshold hp hn]
  simp only [normal,outside same]

/-- The caller only needs agreement on the portion of the range that
    can be inspected. Oversized, invalid and unmapped ranges read no data. -/
theorem footprint (hp : Signed p) (hn : Signed n) {a b : Memory}
    (same : 0 ≤ n → 0 ≤ p → n.toNat ≤ limit → p.toNat + n.toNat ≤ size →
      ∀ i < n.toNat, a (p.toNat+i) = b (p.toNat+i)) (fuel : Nat) :
    execute a size limit p n fuel = execute b size limit p n fuel := by
  rw [threshold hp hn,threshold hp hn]
  simp only [normal]
  split
  · rfl
  · split
    · rfl
    · split
      next room => rw [outside (same (by omega) (by omega) (by omega) room)]
      · rfl

end ReadHelpers.Input
