import Expressions.Entry

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

open BufferCore (word)

def begins (g : Guest) (xs : Array UInt8) (b : Nat) :=
  runAt (reference g).meter false 2 (start xs b)

theorem first_denied (g : Guest) {xs : Array UInt8} (h : xs.size ≤ bound) :
    (begins g xs 0).phase = .refused ∧ (begins g xs 0).world = (placed g xs 0).refuse := by
  obtain ⟨r,entry,ok⟩ := installed g h 0
  unfold begins
  rw [meter_run,runAt,entry,runAt,runAt]
  have hi := ok.index
  have amount : (placed g xs 0).fuel = 0 := rfl
  cases g with
  | interpreter =>
    change r 14 = some 0#64 at hi
    simp [tick,reference,reader,reader1,unitStep,exec,charge,BufferCore.exec,
      assign,ok.len,hi,amount,finish]
  | compiler =>
    change r 13 = some 0#64 at hi
    simp [tick,reference,writer,writer1,unitStep,exec,charge,BufferCore.exec,
      assign,ok.len,hi,amount,finish]

def route (xs : Array UInt8) := if xs.size = 0 then 3 else 2

theorem first_paid (g : Guest) {xs : Array UInt8} (h : xs.size ≤ bound) (b : Nat) :
    ∃ r, begins g xs (b+1) = ⟨.live (route xs),r,(placed g xs (b+1)).pay⟩ ∧ Setup g xs r := by
  obtain ⟨r,entry,ok⟩ := installed g h (b+1)
  have cmp : (0#64).slt (word xs.size) = decide (0 < xs.size) := by
    have w : (word xs.size).toInt = ↑xs.size := by
      unfold bound at h
      change (BitVec.ofInt 64 (↑xs.size)).toInt = _
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.slt_iff_toInt_lt,w]
  have amount : (placed g xs (b+1)).fuel ≠ 0 := Nat.succ_ne_zero _
  unfold begins
  rw [meter_run,runAt,entry,runAt,runAt]
  have target : (if (if (0#64).slt (word xs.size) then (1 : Word) else 0) = 0
      then 3 else 2) = route xs := by
    rw [cmp,route]
    cases xs.size with | zero => rfl | succ n => simp
  have hi := ok.index
  cases g with
  | interpreter =>
    change ∃ u, unitStep _ true reader1 = _ ∧ _
    change r 14 = some 0#64 at hi
    simp only [unitStep,reader1,List.foldl_cons,List.foldl_nil,exec,charge,BufferCore.exec,
      assign,readReg,ok.len,hi,BufferCore.Bin.eval,if_neg amount,finish,↓reduceIte,target]
    exact ⟨_,rfl,ok.basePtr,ok.len,ok.result,ok.index,ok.fail,ok.payload⟩
  | compiler =>
    change ∃ u, unitStep _ true writer1 = _ ∧ _
    change r 13 = some 0#64 at hi
    simp only [unitStep,writer1,List.foldl_cons,List.foldl_nil,exec,charge,BufferCore.exec,
      assign,readReg,ok.len,hi,BufferCore.Bin.eval,if_neg amount,finish,↓reduceIte,target]
    exact ⟨_,rfl,ok.basePtr,ok.len,ok.result,ok.index,ok.fail,ok.payload⟩

end Air

end Expressions
