import ExpressionCompiler.Unary

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- The constant prefix of block 31 contains a four-operation sequence
-- per byte. Relate the complete sequence to consecutive heap stores.
def fixed (j offset : Nat) : Bytes → List Op
  | [] => []
  | x::xs => .base (.lit (j+1) (word offset)) :: .base (.bin .add j 2 (j+1)) ::
    .base (.lit (j+2) (word x.toNat)) :: .base (.store j (j+2)) ::
    fixed (j+4) (offset+1) xs

def trailer := writer31.ops.drop 120

theorem header_ops : writer31.ops = fixed 92 0 declarations ++ trailer := by decide +kernel

theorem fixed_step {r : Regs} {w : World} {j offset p} (x : Byte)
    (fresh : 15 < j) (a : r 2 = some (word p))
    (hi : p+offset ≤ 65536) (ok : w.heap.writable (p+offset)) :
    ∃ u, (fixed j offset [x]).foldl exec (live 31 r w) =
        live 31 u (w.store (p+offset) (UInt8.ofBitVec x)) ∧ u 2 = r 2 ∧ u 15 = r 15 := by
  have addr : (word p + word offset).toNat = p+offset := by rw [plus,value hi]
  have small := x.isLt
  have v : UInt8.ofNat (word x.toNat).toNat = UInt8.ofBitVec x := by
    rw [value (by omega)]
    exact UInt8.toBitVec_inj.mp (by rw [UInt8.toBitVec_ofNat',BitVec.ofNat_toNat];rfl)
  have ne : 2 ≠ j+1 := by omega
  simp only [fixed,live,List.foldl_cons,List.foldl_nil,exec,BufferCore.exec,assign,
    readReg,if_neg ne,if_neg (by omega : j ≠ j+2),a,BufferCore.Bin.eval,addr,v,if_pos ok,↓reduceIte]
  refine ⟨_,rfl,?_,?_⟩
  · simp only [readReg,if_neg (by omega : 2 ≠ j+2),if_neg (by omega : 2 ≠ j),if_neg ne,a]
  simp only [readReg,if_neg (by omega : 15 ≠ j+2),if_neg (by omega : 15 ≠ j+1),
    if_neg (by omega : 15 ≠ j)]

theorem fixed_all {r : Regs} {w : World} {j offset p} (bs : Bytes)
    (fresh : 15 < j) (a : r 2 = some (word p))
    (lo : w.heap.floor ≤ p+offset) (hi : p+offset+bs.length ≤ w.heap.top)
    (limit : w.heap.top ≤ 65536) :
    ∃ u, (fixed j offset bs).foldl exec (live 31 r w) =
        live 31 u (stores w (p+offset) bs) ∧ u 2 = r 2 ∧ u 15 = r 15 := by
  induction bs generalizing r w j offset with
  | nil => exact ⟨r,rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at hi
    obtain ⟨u,e,b,c⟩ := fixed_step (w := w) x fresh a (by omega) ⟨lo,by omega⟩
    let w' := w.store (p+offset) (UInt8.ofBitVec x)
    obtain ⟨v,f,g,h⟩ := ih (w := w') (offset := offset+1)
      (by omega : 15 < j+4) (b.trans a)
      (by change w.heap.floor ≤ _;omega) (by change _ ≤ w.heap.top;omega) limit
    have eq : fixed j offset (x::xs) = fixed j offset [x] ++ fixed (j+4) (offset+1) xs := rfl
    rw [eq,List.foldl_append,e,stores,Nat.add_assoc p offset 1]
    exact ⟨v,f,g.trans b,h.trans c⟩

end ExpressionCompiler
