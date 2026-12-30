import RecursiveWasm.Chain

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

def emptyTape := quiet 1 15 ++ [(1,Event.returned offset)]

theorem empty_run (p b) :
    Follows fromAIR p (start fromAIR 0 b) emptyTape (.done (word offset) b) := by rfl

def thenArm := suffix [.long 4294967296,.set 5,.get 0,.get 5,.mul,.set 4,.get 4,.ret]
def afterLoad := suffix [.set 6,.long 4294967296,.set 9,.get 0,.get 9,.mul,.set 8,
  .int 1,.call 0,.get 6,.call 8,.set 10,.get 8,.get 10,.add,.set 7,.get 7,.ret]
def loadArm := Code.op (.get 0) (.op .wrap (.op .load8 (.op .extend afterLoad)))

def registers (n : Nat) : Locals := fun i =>
  match i with
  | 0 => some (.i64 (word 1024))
  | 1 => some (.i64 (word n))
  | j+2 => fromAIR.main.locals[j]?.map zero

def beforeBranch (n : Nat) (v : Val) : Frame :=
  ⟨⟨.op (.set 2) (.op (.get 2) (.cond thenArm loadArm (.op .unreachable .stop))),[]⟩,
    writeLocal (registers n) 3 (.i64 (word 0)),[v]⟩

def nonempty (n : Nat) := writeLocal (writeLocal (registers n) 3 (.i64 (word 0))) 2 (.i32 0)

def loaded (n : Nat) (v : Word) : Frame := ⟨⟨afterLoad,labels⟩,nonempty n,[.i64 v]⟩

def loadedTicks (x : Byte) : Tape := quiet 1 10 ++ [(1,.read 1024 x),(1,.quiet)]

theorem load_run (p : Page) (n b : Nat) (bound : n+1 ≤ 4096) :
    Follows fromAIR p (start fromAIR (n+1) b) (loadedTicks (p 1024))
      (.live (loaded (n+1) (word (p 1024).val)) [] b) := by
  have cmp : Follows fromAIR p (start fromAIR (n+1) b) (quiet 1 5)
      (.live (beforeBranch (n+1) (bit (word (n+1) == word 0))) [] b) := by rfl
  have ne : word (n+1) ≠ word 0 := by
    intro eq
    have q := congrArg BitVec.toNat eq
    rw [word_eq (by omega),word_eq (by decide)] at q
    omega
  have c : bit (word (n+1) == word 0) = .i32 0 := by simp [bit,ne]
  rw [c] at cmp
  have load : Follows fromAIR p (.live (beforeBranch (n+1) (.i32 0)) [] b)
      (quiet 1 5 ++ [(1,.read 1024 (p 1024)),(1,.quiet)])
      (.live (loaded (n+1) ((BitVec.ofNat 32 (p 1024).val).zeroExtend 64)) [] b) := by rfl
  have widen (x : Byte) : (BitVec.ofNat 32 x.val).zeroExtend 64 = word x.val := by
    apply BitVec.eq_of_toNat_eq
    simp [word,Nat.mod_eq_of_lt (show x.val < 4294967296 by omega),
      Nat.mod_eq_of_lt (show x.val < 18446744073709551616 by omega)]
  rw [widen] at load
  exact cmp.join load

def rootRegs (n x : Nat) :=
  writeLocal (writeLocal (writeLocal (nonempty n) 6 (.i64 (word x)))
    9 (.i64 (word 4294967296))) 8 (.i64 (word offset))

def rootFrame (n x : Nat) : SavedFrame :=
  ⟨8,⟨⟨suffix [.set 10,.get 8,.get 10,.add,.set 7,.get 7,.ret],labels⟩,rootRegs n x,[]⟩⟩

def initialDebit (n x : Nat) : Frame :=
  ⟨⟨suffix [.call 0,.get 6,.call 8,.set 10,.get 8,.get 10,.add,.set 7,.get 7,.ret],labels⟩,
    rootRegs n x,[.i32 1]⟩

def initialPaid (n x : Nat) : Frame :=
  ⟨⟨suffix [.get 6,.call 8,.set 10,.get 8,.get 10,.add,.set 7,.get 7,.ret],labels⟩,
    rootRegs n x,[]⟩

def beforePay (x : Byte) := loadedTicks x ++ quiet 1 8
def zeroTape (x : Byte) := beforePay x ++ [(1,Event.refused)]
def paidTape (x : Byte) := beforePay x ++ [(1,Event.paid),(1,.quiet),(1,.enter 8 x.val)]

theorem before_first (p n b) (bound : n+1 ≤ 4096) :
    Follows fromAIR p (start fromAIR (n+1) b) (beforePay (p 1024))
      (.live (initialDebit (n+1) (p 1024).val) [] b) :=
  (load_run p n b bound).join (ys := quiet 1 8) (by rfl)

theorem no_credit (p n) (bound : n+1 ≤ 4096) :
    Follows fromAIR p (start fromAIR (n+1) 0) (zeroTape (p 1024)) (.exhausted [] (initialDebit (n+1) (p 1024).val)) :=
  (before_first p n 0 bound).join (ys := [(1,.refused)]) (by rfl)

theorem first_debit (p n b) (bound : n+1 ≤ 4096) :
    Follows fromAIR p (start fromAIR (n+1) (b+1)) (beforePay (p 1024) ++ [(1,.paid)])
      (.live (initialPaid (n+1) (p 1024).val) [] b) :=
  (before_first p n (b+1) bound).join (ys := [(1,.paid)]) (by rfl)

theorem first_call (p : Page) (n b) (bound : n+1 ≤ 4096) :
    Follows fromAIR p (start fromAIR (n+1) (b+1)) (paidTape (p 1024))
      (inside 0 (p 1024).val [rootFrame (n+1) (p 1024).val] b) := by
  have push : Follows fromAIR p (.live (initialPaid (n+1) (p 1024).val) [] b)
      [(1,.quiet),(1,.enter 8 (word (p 1024).val).toNat)]
      (inside 0 (p 1024).val [rootFrame (n+1) (p 1024).val] b) := by rfl
  rw [word_eq (by omega : (p 1024).val < 2^64)] at push
  exact (first_debit p n b bound).join push

end RecursiveWasm
