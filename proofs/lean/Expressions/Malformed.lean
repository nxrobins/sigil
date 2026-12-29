import Expressions.First

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

open BufferCore (word base)

def failed (g : Guest) (xs : Array UInt8) (b : Nat) (n : Nat) (w : World) :=
  ∃ r, runAt (reference g).meter false n (start xs b) =
    ⟨.done (failureWord xs), r, w.send (failureWord xs)⟩

theorem empty (g : Guest) (b : Nat) : failed g #[] (b+1) 4 (placed g #[] (b+1)).pay := by
  obtain ⟨r,enter,ok⟩ := first_paid g (xs := #[]) (by decide) b
  have f := ok.fail
  have pl := ok.payload
  rw [begins] at enter
  unfold failed
  rw [show 4 = 2+2 from rfl,run_more,enter,meter_run]
  cases g with
  | interpreter =>
    change r 7 = some _ at f
    change r 11 = some (word (ptr #[])+21) ∧ r 13 = r 11 at pl
    simp [route,runAt,tick,reference,reader,reader3,reader43,unitStep,exec,BufferCore.exec,
      finish,assign,readReg,extraValue,Extra.eval,BufferCore.Bin.eval,pl.2,pl.1,f]
  | compiler =>
    change r 9 = some _ at f
    have ht : r 14 = some 0 := pl.1
    simp [route,runAt,tick,reference,writer,writer3,writer32,unitStep,exec,BufferCore.exec,
      finish,assign,readReg,extraValue,Extra.eval,ht,f]

theorem read_first (g : Guest) {xs : Array UInt8} (b : Nat) {v : UInt8}
    (first : xs[0]? = some v) :
    (placed g xs (b+1)).pay.heap.read base = some v := by
  have pos : 0 < xs.size := (Array.getElem?_eq_some_iff.mp first).choose
  have ne : base ≠ ptr xs := by unfold ptr; omega
  unfold placed
  rw [Heap.read,if_pos (by simp [World.pay,World.store,World.grow,initialHeap,ptr,Heap.write];omega)]
  change ((initialHeap g xs).write (ptr xs) 1).cells base = _
  rw [BufferCore.write_frame ne]
  simpa [initialHeap,Heap.start] using first

theorem operator_first (g : Guest) {xs : Array UInt8} (h : xs.size ≤ bound) (b : Nat)
    {v : UInt8} (first : xs[0]? = some v) (nz : v ≠ 0) :
    failed g xs (b+1) 5 ((placed g xs (b+1)).pay.load base v) := by
  have pos : 0 < xs.size := (Array.getElem?_eq_some_iff.mp first).choose
  have route₂ : route xs = 2 := if_neg (by omega)
  have ne : word v.toNat ≠ 0#64 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    have hi := v.toBitVec.isLt
    change v.toNat < 2^8 at hi
    simp only [word,BitVec.toNat_ofNat] at z
    exact nz (UInt8.toNat_inj.mp (by change v.toNat = 0; omega))
  have load := read_first g b first
  obtain ⟨r,enter,ok⟩ := first_paid g h b
  rw [begins,route₂] at enter
  have f := ok.fail
  have pl := ok.payload
  have ip := ok.basePtr
  have hi := ok.index
  have addr : (word base + 0#64).toNat = base := rfl
  unfold failed
  rw [show 5 = 2+3 from rfl,run_more,enter,meter_run]
  cases g with
  | interpreter =>
    change r 7 = some _ at f
    change r 14 = some 0#64 at hi
    change r 11 = some (word (ptr xs)+21) ∧ r 13 = r 11 at pl
    simp [runAt,tick,reference,reader,reader2,reader5,reader12,unitStep,exec,BufferCore.exec,
      finish,assign,readReg,extraValue,Extra.eval,BufferCore.Bin.eval,ip,hi,pl.2,pl.1,
      ne,f,load,addr,-BitVec.add_zero,-BitVec.toNat_add]
  | compiler =>
    change r 9 = some _ at f
    change r 13 = some 0#64 at hi
    have ht : r 14 = some 0#64 := pl.1
    simp [runAt,tick,reference,writer,writer2,writer5,writer15,unitStep,exec,BufferCore.exec,
      finish,assign,readReg,extraValue,Extra.eval,BufferCore.Bin.eval,ip,hi,ht,
      ne,f,load,addr,-BitVec.add_zero,-BitVec.toNat_add]

theorem short_literal (g : Guest) {xs : Array UInt8} (short : xs.size < 9) (b : Nat)
    (first : xs[0]? = some 0) :
    failed g xs (b+1) 5 ((placed g xs (b+1)).pay.load base 0) := by
  have h : xs.size ≤ bound := by unfold bound; omega
  have pos : 0 < xs.size := (Array.getElem?_eq_some_iff.mp first).choose
  have route₂ : route xs = 2 := if_neg (by omega)
  have load := read_first g b first
  obtain ⟨r,enter,ok⟩ := first_paid g h b
  rw [begins,route₂] at enter
  have f := ok.fail
  have ip := ok.basePtr
  have hi := ok.index
  have addr : (word base + 0#64).toNat = base := rfl
  have cmp : (word xs.size).slt 9#64 = true := by
    have w : (word xs.size).toInt = ↑xs.size := by
      change (BitVec.ofInt 64 (↑xs.size)).toInt = _
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [BitVec.slt_iff_toInt_lt,w]
    exact (show (↑xs.size : Int) < 9 by omega)
  have zero : word 0 = 0#64 := rfl
  unfold failed
  rw [show 5 = 2+3 from rfl,run_more,enter,meter_run]
  cases g with
  | interpreter =>
    change r 7 = some _ at f
    change r 14 = some 0#64 at hi
    simp [runAt,tick,reference,reader,reader2,reader4,reader6,unitStep,exec,BufferCore.exec,
      finish,assign,readReg,extraValue,Extra.eval,BufferCore.Bin.eval,ip,hi,ok.len,
      zero,cmp,f,load,addr,-BitVec.add_zero,-BitVec.toNat_add]
  | compiler =>
    change r 9 = some _ at f
    change r 13 = some 0#64 at hi
    simp [runAt,tick,reference,writer,writer2,writer4,writer6,unitStep,exec,BufferCore.exec,
      finish,assign,readReg,extraValue,Extra.eval,BufferCore.Bin.eval,ip,hi,ok.len,
      zero,cmp,f,load,addr,-BitVec.add_zero,-BitVec.toNat_add]

end Air

end Expressions
