import Expressions.Programs
import Expressions.Transfer

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

open BufferCore (args word base)

def ptr (xs : Array UInt8) := base + xs.size
def amount (g : Guest) (n : Nat) :=
  match g with
  | .interpreter => n + 21
  | .compiler => n * 3 + 37

def initialHeap (g : Guest) (xs : Array UInt8) :=
  {Heap.start xs with top := ptr xs + amount g xs.size}

def placed (g : Guest) (xs : Array UInt8) (b : Nat) : World :=
  ((World.start xs b).grow (amount g xs.size) (initialHeap g xs)).store (ptr xs) 1

def startIndex : Guest → Nat
  | .interpreter => 14
  | .compiler => 13

def failureSlot : Guest → Nat
  | .interpreter => 7
  | .compiler => 9

def failureWord (xs : Array UInt8) : Word := word (ptr xs) * 4294967296 + 1

structure Setup (g : Guest) (xs : Array UInt8) (r : Regs) : Prop where
  basePtr : r 0 = some (word base)
  len : r 1 = some (word xs.size)
  result : r 2 = some (word (ptr xs))
  index : r (startIndex g) = some 0
  fail : r (failureSlot g) = some (failureWord xs)
  payload : match g with
    | .interpreter => r 11 = some (word (ptr xs)+21) ∧ r 13 = r 11
    | .compiler => r 14 = some 0 ∧ r 15 = some (word (ptr xs)+36)

theorem reserve {xs : Array UInt8} (h : xs.size ≤ bound) (g : Guest) :
    (Heap.start xs).reserve (amount g xs.size) = some (initialHeap g xs) := by
  unfold bound at h
  rw [Heap.reserve,if_pos (by cases g <;> simp [amount,Heap.start,base] <;> omega)]
  rfl

theorem output_slot (g xs) : (initialHeap g xs).writable (ptr xs) := by
  cases g <;> simp [Heap.writable,initialHeap,Heap.start,ptr,amount]

theorem readReg (r : Regs) (i j : Nat) (v : Word) :
    BufferCore.put r i v j = if j = i then some v else r j := rfl

theorem installed (g : Guest) {xs : Array UInt8} (h : xs.size ≤ bound) (b : Nat) :
    ∃ r, tick (reference g) true (start xs b) = ⟨.live 1,r,placed g xs b⟩ ∧
      Setup g xs r := by
  have h₁ : args xs 1 = some (word xs.size) := rfl
  have h₂ : (word (ptr xs)).toNat = ptr xs := by
    unfold ptr base word
    unfold bound at h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have a : (word xs.size + 21#64).toNat = amount .interpreter xs.size := by
    change (BitVec.ofNat 64 xs.size + BitVec.ofNat 64 21).toNat = xs.size+21
    unfold bound at h
    rw [←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have c : (word xs.size * 3#64 + 37#64).toNat = amount .compiler xs.size := by
    change (BitVec.ofNat 64 xs.size * BitVec.ofNat 64 3 + BitVec.ofNat 64 37).toNat = xs.size*3+37
    unfold bound at h
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p : (Heap.start xs).top = ptr xs := rfl
  cases g
  · change ∃ r, unitStep (start xs b) true reader0 = _ ∧ _
    simp [unitStep,reader0,exec,BufferCore.exec,finish,assign,start,readReg,
      BufferCore.Bin.eval,h₁,h₂,a,p,World.start,World.grow,reserve h,output_slot,
      -BitVec.toNat_add]
    exact ⟨_,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change ∃ r, unitStep (start xs b) true writer0 = _ ∧ _
    simp [unitStep,writer0,exec,BufferCore.exec,finish,assign,start,readReg,
      BufferCore.Bin.eval,h₁,h₂,c,p,World.start,World.grow,reserve h,output_slot,
      -BitVec.toNat_add]
    exact ⟨_,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Air

end Expressions
