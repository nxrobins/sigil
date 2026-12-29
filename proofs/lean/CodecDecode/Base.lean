import CodecLoops.Evidence

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Histories are newest first. The report stops immediately before the
-- return block, which may still replace the error tag with the success tag.
structure Report where
  steps : Nat
  fee : Nat
  pc : Nat
  ok : Bool
  data : Bytes
  log : History

def Report.result (z : Report) := if z.ok then some z.data else none
def Report.prefix (n f : Nat) (z : Report) := {z with steps := n+z.steps, fee := f+z.fee}
def bad (n f pc : Nat) (data : Bytes) (log : History) : Report := ⟨n,f,pc,false,data,log⟩
def good (n pc : Nat) (data : Bytes) (log : History) : Report := ⟨n,1,pc,true,data,.debit::log⟩

def initLog (xs : Array Byte) (cap : Nat) : History :=
  [.write (delta xs) 1,.alloc (delta xs) cap]

def answer (x : Byte) (log : History) : History :=
  .call x.val (index x) :: .debit :: log

def emit (xs : Array Byte) (j : Nat) (x : Byte) (log : History) : History :=
  .write (delta xs+j) x :: log

def terminal (t : Tool) (z : Report) (xs : Array Byte) (r : Regs) : Prop :=
  if z.ok then
    (if t = .decode then z.pc = 6 ∧ r 4 = some (delta xs) ∧ r 19 = some (z.data.length+1)
     else z.pc = 29 ∧ r 2 = some (delta xs) ∧ r 16 = some (z.data.length+1))
  else
    r 11 = some (packed xs 1) ∧
    (if t = .decode then z.pc ∈ [2,7,10,17,18,23,28,34,38]
     else z.pc ∈ [7,15,16,19,22,27])

def Ready (t : Tool) (xs : Array Byte) (cap b : Nat) (s : State) (z : Report) : Prop :=
  z.data.length < cap ∧ ∃ r, advance t z.steps s =
    active z.pc r xs (1::z.data) cap b z.log ∧ terminal t z xs r

theorem before {t xs cap b s u n f z} (stepEq : advance t n s = u)
    (rest : Ready t xs cap b u z) : Ready t xs cap b s (Report.prefix n f z) := by
  obtain ⟨space,r,eq,keys⟩ := rest
  refine ⟨space,r,?_,keys⟩
  simp only [Report.prefix,combine t n,stepEq,eq]

theorem notPad {x : Byte} (h : x ≠ 61) : x.val ≠ 61 := fun e => h (Fin.ext e)

theorem resetTag (xs : Bytes) (cap : Nat) :
    (filled (1::xs) cap).setIfInBounds 0 (some 0) = filled (0::xs) cap := by
  apply Array.toList_inj.mp
  simp [filled]

structure SK (r : Regs) (xs : Array Byte) (i j c d : Nat) : Prop where
  base : r 0 = some 1024
  len : r 1 = some xs.size
  dst : r 2 = some (delta xs)
  err : r 11 = some (packed xs 1)
  pos : r 15 = some i
  off : r 16 = some (j+1)
  carry : r 17 = some c
  scale : r 18 = some d

structure BK (r : Regs) (xs : Array Byte) (i j : Nat) : Prop where
  base : r 0 = some 1024
  len : r 1 = some xs.size
  dst : r 4 = some (delta xs)
  err : r 11 = some (packed xs 1)
  pos : r 18 = some i
  off : r 19 = some (j+1)

macro "dw" "[" hs:term,* "]" : tactic =>
  `(tactic| walk [entry2,entry3,offset,answer,emit,Fin.val_ofNat,$[$hs:term],*])

end Codec.Decoders
