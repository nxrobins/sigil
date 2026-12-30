import Codec.Encode
import Codec.Receive

namespace Codec

theorem inverse (xs ys : Bytes) : Block.decode xs = some ys ↔ format ys = xs := by
  rw [Block.length_check,Block.scan_eq]

theorem unique (x y : Bytes) (h : format x = format y) : x = y := by
  have hx := (inverse (format y) x).2 h
  exact Option.some.inj (hx.symm.trans ((inverse (format y) y).2 rfl))

theorem decoders (xs : Bytes) : Block.decode xs = Stream.decode xs := by
  rw [Block.length_check,Stream.decode,Stream.same]

theorem accepted (xs : Bytes) : (Block.decode xs).isSome ↔ Canonical xs := by
  simp only [Canonical,Option.isSome_iff_exists]
  exact exists_congr (fun _ => inverse _ _)

theorem malformed (xs : Bytes) : Block.decode xs = none ↔ ¬Canonical xs := by
  rw [←accepted]
  cases Block.decode xs <;> simp

theorem roundtrip (xs : Bytes) : Block.decode (Stream.encode xs) = some xs ∧
    Stream.decode (Block.encode xs) = some xs := by
  rw [Stream.encode_correct,Block.encode_correct,←decoders,inverse]
  simp

inductive Tool where
  | encode | streamEncode | decode | streamDecode
deriving Repr, DecidableEq

def Tool.encoder : Tool → Bool
  | .encode | .streamEncode => true
  | _ => false

def Tool.limit (t : Tool) : Nat := if t.encoder then 4096 else 5464

def Tool.compute : Tool → Bytes → Bytes
  | .encode,xs => Block.encode xs
  | .streamEncode,xs => Stream.encode xs
  | .decode,xs => tag (Block.decode xs)
  | .streamDecode,xs => tag (Stream.decode xs)

def Tool.space (t : Tool) (n : Nat) :=
  match t with
  | .encode => (n/3)*4 + if n-(n/3)*3 = 0 then 0 else 4
  | .streamEncode => ((n+2)/3)*4
  | .decode => n/4*3+1
  | .streamDecode => n*3/4+1

def Meets (encoding : Bool) (src result : Bytes) : Prop :=
  if encoding then result = format src else
  (¬Canonical src ∧ result = [1]) ∨ ∃ payload, format payload = src ∧ result = 0::payload

theorem contract (t : Tool) (xs : Bytes) : Meets t.encoder xs (t.compute xs) := by
  cases t with
  | encode => exact Block.encode_correct _
  | streamEncode => exact Stream.encode_correct _
  | decode | streamDecode =>
    simp only [Meets,Tool.encoder,Tool.compute,←decoders,Bool.false_eq_true,↓reduceIte]
    cases h : Block.decode xs with
    | none => exact .inl ⟨(malformed _).1 h,rfl⟩
    | some p => exact .inr ⟨p,(inverse _ _).1 h,rfl⟩

theorem deterministic {a b xs k} (ha : Meets k xs a) (hb : Meets k xs b) : a = b := by
  unfold Meets at ha hb
  split at ha
  · rename_i h
    rw [if_pos h] at hb
    exact ha.trans hb.symm
  · rename_i h
    rw [if_neg h] at hb
    rcases ha with ⟨bad,rfl⟩|⟨p,ok,rfl⟩ <;> rcases hb with ⟨bad',rfl⟩|⟨q,ok',rfl⟩
    · rfl
    · exact False.elim (bad ⟨q,ok'⟩)
    · exact False.elim (bad' ⟨p,ok⟩)
    · rw [unique p q (ok.trans ok'.symm)]

theorem fits (t : Tool) (xs : Bytes) : (t.compute xs).length ≤ t.space xs.length := by
  have h := contract t xs
  cases t <;> simp only [Meets,Tool.encoder,Tool.space,Bool.false_eq_true,↓reduceIte] at h ⊢
  · rw [h,length]; split <;> omega
  · rw [h,length]; exact Nat.le_refl _
  all_goals
    rcases h with ⟨_,h⟩|⟨payload,eq,h⟩
    · rw [h]; simp
    · rw [h,←eq,List.length_cons]
      have := shape payload
      omega

theorem capacity (t : Tool) (xs : Bytes) (hx : xs.length ≤ t.limit) :
    let start := 1024 + xs.length
    let top := start + t.space xs.length
    start + (t.compute xs).length ≤ top ∧ top ≤ (if t.encoder then 10584 else 10587) ∧
      top ≤ 65536 := by
  have h := fits t xs
  dsimp only
  refine ⟨Nat.add_le_add_left h _,?_⟩
  cases t <;> simp only [Tool.space,Tool.limit,Tool.encoder,Bool.false_eq_true,↓reduceIte] at *
  all_goals try split
  all_goals omega

end Codec
