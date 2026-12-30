import ResultWasm.Machine
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def quiet (n : Nat) : Tape := List.replicate n .quiet

def buildTicks (t x : Nat) : Tape :=
  [.quiet,.pay,.quiet,.alloc 12,.quiet,.quiet,.quiet,.putTag t,
   .quiet,.quiet,.putField x,.quiet,.quiet]

def digitTicks (x : Nat) : Tape :=
  if x < 48 then quiet 12 ++ buildTicks 0 1
  else if 57 < x then quiet 20 ++ buildTicks 0 2
  else quiet 24 ++ buildTicks 1 (x-48)

def tagOf (x : Nat) := (decide (decimal x)).toNat
def valOf (x : Nat) := if decimal x then x - 48 else errorCode x

def digitState (o v x c cs a) :=
  State.live (beginFn o v .digit [x]) (c::cs) a

def lowerTest (x flag c cs a) :=
  let y := seq [.i64 1,.set 4,.i32 0,.set 5] (record 3 5 4)
  let k := Script.branch y digitHi (seq [.dead])
  State.live ⟨k,[],put (put (regs [x]) 2 48) 1 flag,[flag]⟩ (c::cs) a

def upperTest (x flag c cs a) :=
  let y := seq [.i64 2,.set 9,.i32 0,.set 10] (record 8 10 9)
  let n := seq [.i64 48,.set 13,.get 0,.get 13,.sub,.set 12,.i32 1,.set 14] (record 11 14 12)
  let k := Script.branch y n (seq [.dead])
  let r := put (put (put (put (regs [x]) 2 48) 1 0) 7 57) 6 flag
  State.live ⟨k,[seq [.dead]],r,[flag]⟩ (c::cs) a

theorem init (o v xs mem) :
    Path o v xs (.live (beginFn o v .init []) [] mem) [.quiet] (.initialized mem) :=
  certified [] rfl (by simp [Allowed])

theorem sealed_record (a t x) : (Arena.recorded a t x).sealed := by
  simp [Arena.recorded,Arena.sealed,Slot.data,Slot.width,bytes,little_width]

theorem digit (o v xs) (x : Byte) (c cs) (a : Arena)
    (room : a.bump + 12 ≤ 65536) (sealed : a.sealed) :
    Path o v xs (digitState o v x.val c cs a) (digitTicks x.val)
      (.live (c.push a.bump) cs (a.recorded (tagOf x.val) (valOf x.val))) := by
  have source : x.val < 2^64 := by omega
  have small : x.val < 2^63 := by omega
  have diff : x.val - 48 < 2^64 := by omega
  have first : Path o v xs (digitState o v x.val c cs a) (quiet 7)
      (lowerTest x.val (decide (x.val < 48)).toNat c cs a) :=
    certified [x.val < 2^63,48 < 2^63] rfl (by simp [Allowed,small])
  by_cases lo : x.val < 48
  · have no : ¬decimal x.val := fun h => Nat.not_lt.mpr h.1 lo
    simp only [lo,decide_true,Bool.toNat_true] at first
    simp only [digitTicks,tagOf,valOf,errorCode,lo,no,if_true,if_false,decide_false,Bool.toNat_false]
    apply first.join (b := quiet 5 ++ buildTicks 0 1)
    exact certified [a.sealed,a.bump + 12 ≤ 65536,a.bump = a.bump,0 < 2^32,
      a.bump+4 = a.bump+4,1 < 2^64] rfl (by simp [Allowed,sealed,room])
  simp only [lo,decide_false,Bool.toNat_false] at first
  have next : Path o v xs (lowerTest x.val 0 c cs a) (quiet 8)
      (upperTest x.val (decide (57 < x.val)).toNat c cs a) :=
    certified [x.val < 2^63,57 < 2^63] rfl (by simp [Allowed,small])
  by_cases hi : 57 < x.val
  · have no : ¬decimal x.val := fun h => Nat.not_lt.mpr h.2 hi
    simp only [hi,decide_true,Bool.toNat_true] at next
    simp only [digitTicks,tagOf,valOf,errorCode,lo,hi,no,if_true,if_false,decide_false,Bool.toNat_false]
    apply (first.join next).join (b := quiet 5 ++ buildTicks 0 2)
    exact certified [a.sealed,a.bump + 12 ≤ 65536,a.bump = a.bump,0 < 2^32,
      a.bump+4 = a.bump+4,2 < 2^64] rfl (by simp [Allowed,sealed,room])
  have yes : decimal x.val := ⟨by omega,by omega⟩
  simp only [hi,decide_false,Bool.toNat_false] at next
  simp only [digitTicks,tagOf,valOf,lo,hi,yes,if_true,if_false,decide_true,Bool.toNat_true]
  apply (first.join next).join (b := quiet 9 ++ buildTicks 1 (x.val-48))
  exact certified [x.val < 2^64,48 ≤ x.val,a.sealed,a.bump + 12 ≤ 65536,a.bump = a.bump,1 < 2^32,
    a.bump+4 = a.bump+4,x.val-48 < 2^64] rfl (by simp [Allowed,sealed,room,diff,yes.1,source])

end ResultWasm
