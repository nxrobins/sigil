import CodecTyped.Safety
import CodecTyped.Trace

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Observed where
  typed : List Nat
  lowered : List Nat
  code : Capture
deriving DecidableEq

def accepts (t : Tool) (c : Observed) :=
  decide (c.typed = encode (program t) ∧ c.lowered = c.typed) && matchesCode t c.code

theorem invalidate {t c c'} (h : accepts t c = true) (diff : c ≠ c') :
    accepts t c' = false := by
  cases result : accepts t c' with
  | false => rfl
  | true =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h result
    have eq : c.code = c'.code := by
      apply Classical.byContradiction
      intro ne
      have r := no_reuse h.2 ne
      rw [result.2] at r
      contradiction
    cases c; cases c'
    simp_all

structure Verified (t : Tool) (c : Observed) : Prop where
  before : c.typed = encode (program t)
  after : c.lowered = c.typed
  formed : wellFormed (program t) = true
  earlier : Air.Evidence t c.code
  complete : (layout t).length = (entry t).blocks.length
  connected : Bridge t (layout t)
  direct : ∀ xs b k n out, Direct.resultAt t xs b k n out ↔
    (reached t xs b k).phase = .done n ∧ (reached t xs b k).world = out
  annotations : ∀ xs b k n out,
    Direct.checkedAt t xs b k n out ↔ Direct.resultAt t xs b k n out
  returns : ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b k n out,
    let p := schedule t xs
    Direct.resultAt t xs b k n out ↔
      p.fee ≤ b ∧ p.ticks ≤ k ∧ n = pointer t xs ∧ out = expected t xs b p
  cuts : ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b k i, Safe t xs b k (observe t xs b k i)
  full : ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b, (schedule t xs).fee ≤ b →
    (atEnd t xs b).phase = .done (pointer t xs) ∧
      (atEnd t xs b).world = expected t xs b (schedule t xs)
  short : ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b, b < (schedule t xs).fee →
    let p := schedule t xs
    let events := strip (p.fee-b) p.log
    let s := atEnd t xs b
    s.phase = .exhausted ∧ readResult s = none ∧ s.world.credit = 0 ∧
      s.world.log = .refused::events ∧ s.world.output = Loops.image (Loops.delta xs) events
  unique : ∀ c', c ≠ c' → accepts t c' = false

theorem verify {t c} (h : accepts t c = true) : Verified t c := by
  have ok := h
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,Typed.well_formed t,sound ok.2,(completeLayout t).1,connected t,
    Direct.direct_air (connected t),Direct.checked_iff t,fun _ hx => returns_iff hx,fun _ hx => safe hx,
    fun _ hx _ => successful hx,fun _ hx _ => refusal hx,fun _ => invalidate h⟩

-- The second run gets a fresh store and an independent budget. Only
-- an exposed byte sequence can be passed to it.
def roundTrip (e d : Loops.Kind) (xs : Array Byte) (b k i gas l j : Nat) (z : Bytes) :=
  ∃ y, readResult (observe e.tool xs b k i) = some y ∧
    readResult (observe (Decoders.tool d) y.toArray gas l j) = some z

theorem compose {e d : Loops.Kind} {a c : Observed}
    (enc : Verified e.tool a) (dec : Verified (Decoders.tool d) c)
    (xs : Array Byte) (hx : xs.size ≤ 4096) (b k i gas l j : Nat) (z : Bytes) :
    let p := schedule e.tool xs
    let q := schedule (Decoders.tool d) (format xs.toList).toArray
    roundTrip e d xs b k i gas l j z ↔
      p.fee ≤ b ∧ p.ticks ≤ k ∧ q.fee ≤ gas ∧ q.ticks ≤ l ∧ z = 0::xs.toList := by
  have he := (enc.cuts xs (by cases e <;> exact hx) b k i).result
  have hd := dec.cuts (format xs.toList).toArray (by
    rw [List.size_toArray,Codec.length,Array.length_toList]
    cases d <;> change _ ≤ 5464 <;> omega) gas l j
  obtain ⟨alg,_,inv⟩ := Decoders.contractResult d (format xs.toList).toArray
  have back := (inv xs.toList).mpr (by simp)
  simp only [roundTrip,he,Loops.implements_format]
  constructor
  · rintro ⟨_,⟨paid,time,rfl⟩,ok⟩
    rw [hd.result,alg,back] at ok
    exact ⟨paid,time,ok⟩
  rintro ⟨paid,time,ok⟩
  refine ⟨_,⟨paid,time,rfl⟩,?_⟩
  rw [hd.result,alg,back]
  exact ok
end Codec.Typed
