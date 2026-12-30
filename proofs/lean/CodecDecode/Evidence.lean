import CodecDecode.Short

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem contractResult (t : Kind) (xs : Array Byte) :
    (tool t).compute xs.toList = result xs ∧
    (result xs = [1] ↔ ¬Canonical xs.toList) ∧
    (∀ ys, result xs = 0::ys ↔ format ys = xs.toList) := by
  constructor
  · cases t <;> simp [tool,Tool.compute,result,decoders]
  constructor
  · rw [←malformed]
    exact tagged (b := none)
  intro ys
  rw [←inverse]
  exact tagged (b := some ys)

structure Decodes (t : Kind) (xs : Array Byte) (b : Nat) : Prop where
  size : 1024+xs.size+(tool t).space xs.size ≤ 10587
  limits : endTime t xs ≤ (if t = .block then 28692 else 60109) ∧
    chargeDue t xs ≤ (if t = .block then 6831 else 10929)
  through : ∀ k, reached (tool t) xs b k = advance (tool t) k (begin xs b)
  algorithm : (tool t).compute xs.toList = result xs
  invalid : result xs = [1] ↔ ¬Canonical xs.toList
  valid : ∀ ys, result xs = 0::ys ↔ format ys = xs.toList
  correct : ∀ k ys, readResult (reached (tool t) xs b k) = some ys ↔
    chargeDue t xs ≤ b ∧ endTime t xs ≤ k ∧ ys = result xs
  safe : ∀ k i, Safe t xs b k (observe t xs b k i)
  order : spent (trace t xs) = chargeDue t xs
  full : chargeDue t xs ≤ b → Paid t xs b ∧
    ∀ k, Closed (reached (tool t) xs b k) ↔ endTime t xs ≤ k
  short : b < chargeDue t xs → Short t xs b

theorem decodes (t : Kind) (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 5464) :
    Decodes t xs b := by
  have p := predict t hx
  obtain ⟨a,i,v⟩ := contractResult t xs
  exact ⟨page t hx,⟨p.count,p.price⟩,fun k => substitution (tool t) (begin xs b) k,
    a,i,v,exactResult t hx b,allCuts t hx b,debits t hx,
    fun h => ⟨paid t hx h,exactTime t hx h⟩,unpaid t hx⟩

structure Verified (t : Kind) (c : Capture) : Prop where
  earlier : Evidence (tool t) c
  execute : ∀ (xs : Array Byte) b, xs.size ≤ 5464 → Decodes t xs b
  lastDebit : ∀ (xs : Array Byte) (ys : Bytes), xs.size ≤ 5464 → format ys = xs.toList →
    let b := chargeDue t xs - 1
    b < chargeDue t xs ∧ (doneAt t xs b).phase = .exhausted ∧
      readResult (doneAt t xs b) = none ∧
      (doneAt t xs b).world.output = some (filled (1::ys) ((tool t).space xs.size))
  invalidate : ∀ c', c ≠ c' → matchesCode (tool t) c' = false

theorem verify {t : Kind} {c : Capture} (h : matchesCode (tool t) c = true) :
    Verified t c :=
  ⟨sound h,decodes t,fun _ _ hx ok => hiddenData t hx ok,fun _ => no_reuse h⟩

theorem sameResult {a b : Capture}
    (left : Verified .block a) (right : Verified .stream b)
    (xs : Array Byte) (hx : xs.size ≤ 5464) {k l fuel gas : Nat} {y z : Bytes}
    (p : readResult (reached .decode xs fuel k) = some y)
    (q : readResult (reached .streamDecode xs gas l) = some z) :
    y = z ∧ y = tag (Codec.Block.decode xs.toList) := by
  have h := ((left.execute xs fuel hx).correct k y).mp p
  have g := ((right.execute xs gas hx).correct l z).mp q
  exact ⟨h.2.2.trans g.2.2.symm,h.2.2⟩

-- Composition is conditional on two separate AIR invocations. No
-- capability to pass private memory between instances is assumed.
theorem compose {a b : Capture} {e d : Kind}
    (enc : Loops.Verified e a) (dec : Verified d b)
    (xs : Array Byte) (hx : xs.size ≤ 4096) {k fuel : Nat} {y : Bytes}
    (p : readResult (reached e.tool xs fuel k) = some y) (gas l : Nat) :
    y.length ≤ 5464 ∧
    (readResult (reached (tool d) y.toArray gas l) = some (0::xs.toList) ↔
      chargeDue d y.toArray ≤ gas ∧ endTime d y.toArray ≤ l) := by
  have h := ((enc.execute xs fuel hx).correct k y).mp p
  have fit : y.length ≤ 5464 := by rw [h.2.2,Codec.length,Array.length_toList]; omega
  have ok := dec.execute y.toArray gas (by simpa)
  have inv := (ok.valid xs.toList).mpr (by simp [h.2.2])
  exact ⟨fit,by rw [ok.correct,inv]; simp⟩

end Codec.Decoders
