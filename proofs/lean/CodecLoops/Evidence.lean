import CodecLoops.Cuts
import CodecLoops.Short

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem implements_format (t : Kind) (xs : Bytes) :
    t.tool.compute xs = format xs := by
  cases t
  · exact Codec.Block.encode_correct xs
  exact Stream.encode_correct xs

theorem limits :
    clock .block 4095 = 2738 ∧ clock .block 4096 = 2737 ∧
    clock .stream 4096 = 16390 ∧ cost .block 4096 = 6828 ∧ cost .stream 4096 = 9559 := by
  decide +kernel

-- This theorem is conditional on the complete observed AIR triple. Both
-- the output and debit schedule refer to the same deterministic execution.
structure Encodes (t : Kind) (xs : Array Byte) (b : Nat) : Prop where
  size : capacity xs = t.tool.space xs.size ∧ 1024+xs.size+capacity xs ≤ 10584
  limits : clock t xs.size ≤ (if t = .block then 2738 else 16390) ∧
    1 ≤ cost t xs.size ∧ cost t xs.size ≤ (if t = .block then 6828 else 9559)
  through : ∀ k, reached t.tool xs b k = advance t.tool k (begin xs b)
  correct : ∀ k ys, readResult (reached t.tool xs b k) = some ys ↔
    cost t xs.size ≤ b ∧ clock t xs.size ≤ k ∧ ys = format xs.toList
  exposed : ∀ k i ys,
    readResult (cut (real t.tool) (entry t.tool).meter (reached t.tool xs b k) i) = some ys ↔
    cost t xs.size ≤ b ∧ clock t xs.size ≤ k ∧ ys = format xs.toList
  algorithm : t.tool.compute xs.toList = format xs.toList
  safe : ∀ k i, Prefix t xs b
    (cut (real t.tool) (entry t.tool).meter (reached t.tool xs b k) i)
  full : cost t xs.size ≤ b →
    (∀ k, Closed (reached t.tool xs b k) ↔ clock t xs.size ≤ k) ∧
    (final t xs b).phase = .done (packed xs (capacity xs)) ∧
    readResult (final t xs b) = some (format xs.toList) ∧
    (final t xs b).world = ⟨xs,some (filled (format xs.toList) (capacity xs)),
      b-cost t xs.size,history t xs⟩
  short : b < cost t xs.size → Refused t xs b (final t xs b)

theorem encodes (t : Kind) (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 4096) :
    Encodes t xs b := by
  have range := bounds t hx
  exact ⟨⟨(sizes xs t).2,range.1⟩,range.2,
    fun k => substitution t.tool (begin xs b) k,
    result_iff t hx b,visible t hx b,implements_format t _,every_cut t hx b,
    fun paid => ⟨on_time t hx paid,(funded t hx paid).2⟩,exhausted t hx⟩

structure Verified (t : Kind) (c : Capture) : Prop where
  earlier : Evidence t.tool c
  execute : ∀ (xs : Array Byte) b, xs.size ≤ 4096 → Encodes t xs b
  order : ∀ xs,
    let z := history t xs
    z.filterMap input = (cells 1024 xs.toList).reverse ∧
    z.filterMap output = (cells (delta xs) (format xs.toList)).reverse ∧
    z.filterMap alloc = [(delta xs,capacity xs)] ∧
    (z.filterMap targets).length = (4*xs.size+2)/3 ∧ spent z = cost t xs.size
  lastDebit : ∀ xs : Array Byte, xs.size ≤ 4096 →
    let z := final t xs (cost t xs.size-1)
    z.phase = .exhausted ∧ readResult z = none ∧
      z.world.output = some (filled ((format xs.toList).take (writtenShort xs.size)) (capacity xs))
  invalidate : ∀ c', c ≠ c' → matchesCode t.tool c' = false

theorem verify {t : Kind} {c : Capture} (h : matchesCode t.tool c = true) :
    Verified t c :=
  ⟨sound h,encodes t,complete_order t,one_short t,fun _ => no_reuse h⟩

theorem same_result {a b : Capture}
    (left : Verified .block a) (right : Verified .stream b)
    (xs : Array Byte) (hx : xs.size ≤ 4096) {k l fuel gas : Nat} {y z : Bytes}
    (oneResult : readResult (reached .encode xs fuel k) = some y)
    (otherResult : readResult (reached .streamEncode xs gas l) = some z) :
    y = z ∧ y = format xs.toList := by
  have p := ((left.execute xs fuel hx).correct k y).mp oneResult
  have q := ((right.execute xs gas hx).correct l z).mp otherResult
  exact ⟨p.2.2.trans q.2.2.symm,p.2.2⟩

end Codec.Loops
