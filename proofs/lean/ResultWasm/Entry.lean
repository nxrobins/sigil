import ResultWasm.Dispatch
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def entryTicks (x y : Nat) : Tape :=
  quiet 10 ++ [Signal.read 0 x] ++ quiet 10 ++ [Signal.read 1 y] ++ quiet 3 ++ [Signal.pay] ++ quiet 3

def entryRegs (xs : Input) (x y : Nat) :=
  let r := put (put (regs [1024,xs.length]) 3 2) 2 0
  let r := put (put r 7 x) 10 1
  put (put r 9 1025) 8 y

def entryTest (o v xs b) :=
  let pc := Script.branch (emptyResult 5 4) (longInput o v) (seq [.i64 0,.ret])
  let r := put (put (regs [1024,List.length xs]) 3 2) 2 b
  State.live ⟨pc,[],r,[b]⟩ [] (fresh xs)

theorem enterPair (o v) (x y : Byte) (tail : Input) (lim : (x::y::tail).length ≤ 4096) :
    let xs := x::y::tail
    let c := afterPair v (entryRegs xs x.val y.val)
    Path o v xs (start o v xs) (entryTicks x.val y.val)
      (.live (beginFn o v .pair [x.val,y.val]) [c] (fresh xs)) := by
  let xs := x::y::tail
  have len : xs.length < 2^63 := by unfold xs; omega
  have first : Path o v xs (start o v xs) (quiet 7)
      (entryTest o v xs (decide (xs.length < 2)).toNat) :=
    certified [xs.length < 2^63,2 < 2^63] rfl (by simp [Allowed,len])
  have long : ¬xs.length < 2 := by simp [xs]
  simp only [long,decide_false,Bool.toNat_false] at first
  have x32 : x.val < 2^32 := by omega
  have y32 : y.val < 2^32 := by omega
  dsimp only
  apply first.join (b := quiet 3 ++ [Signal.read 0 x.val] ++ quiet 10 ++ [Signal.read 1 y.val] ++
    quiet 3 ++ [Signal.pay] ++ quiet 3)
  refine certified [1024 < 2^32,1024 ≤ 1024,1024 < 65536,x.val < 2^32,1025 < 2^64,
    1025 < 2^32,1024 ≤ 1025,1025 < 65536,y.val < 2^32]
    (by cases o <;> rfl) (by simp [Allowed,x32,y32])

def schedule (v : Version) : Input → Tape
  | x::y::tail =>
    let k := classify (x::y::tail)
    entryTicks x.val y.val ++ pairTicks x.val y.val ++
      dispatchTicks (emitOn v k) k.valid.toNat k.payload
  | _ => quiet 16

def finalMem (v : Version) (xs : Input) :=
  let k := classify xs
  after (accumulated (fresh xs) k) (emitOn v k) k.payload

theorem packed_result (v : Version) (xs : Input) :
    let k := classify xs
    packed xs (predict v xs) = packAt ((fresh xs).bump+k.storage) (emitOn v k) := by
  dsimp only
  unfold packed
  rw [(charges v xs).2]
  match xs with
  | [] | [_] => simp [predict,classify,emitOn,packAt]
  | x::y::tail =>
    simp only [predict,Plan.prepend,terminal,demand]
    cases classify (x::y::tail) <;> cases v <;>
      simp [packAt,emitOn,Route.valid,Route.storage,fresh,Arena.bump,Slot.width]

theorem short_return (o v xs l a) (r : Registers) (hr : r 0 = 1024) :
    Path o v xs (.live ⟨emptyResult 5 4,l,r,[]⟩ [] a) (quiet 8)
      (.returned (scaled (r 0) 4294967296) a) :=
  certified [scaled (r 0) 4294967296 < 2^64] rfl (by simp [Allowed,hr,scaled_exact])

theorem short_start (o v xs) (small : List.length xs < 2) :
    Path o v xs (start o v xs) (quiet 16)
      (.returned (scaled 1024 4294967296) (fresh xs)) := by
  let r := put (put (regs [1024,xs.length]) 3 2) 2 1
  let labels := [seq [.i64 0,.ret]]
  have first : Path o v xs (start o v xs) (quiet 8)
      (.live ⟨emptyResult 5 4,labels,r,[]⟩ [] (fresh xs)) := by
    unfold r
    match xs with
    | [] => exact certified [0 < 2^63,2 < 2^63] rfl (by simp [Allowed])
    | [_] => exact certified [1 < 2^63,2 < 2^63] rfl (by simp [Allowed])
    | _::_::_ => simp at small; omega
  have last := short_return o v xs labels (fresh xs) r rfl
  rw [show r 0 = 1024 from rfl] at last
  exact first.join last

theorem execution (o v) (xs : Input) (lim : xs.length ≤ 4096) :
    Path o v xs (start o v xs) (schedule v xs)
      (.returned (packed xs (predict v xs)) (finalMem v xs)) := by
  rw [packed_result]
  match xs with
  | [] =>
    simp only [classify,emitOn,packAt,Bool.false_eq_true,if_false]
    exact short_start o v [] (by decide)
  | [x] =>
    simp only [classify,emitOn,packAt,Bool.false_eq_true,if_false]
    exact short_start o v [x] (by simp)
  | x::y::tail =>
    let xs := x::y::tail
    let r := entryRegs xs x.val y.val
    have room : (fresh xs).bump + 61 ≤ 65536 := by change 1024+xs.length+61 ≤ _; unfold xs; omega
    have go := enterPair o v x y tail lim
    have mid := pair o v xs x y tail (afterPair v r) [] (fresh xs) (by omega) rfl
    exact (go.join mid).join
      (dispatch_route o v xs r rfl (fresh xs) (classify xs) (has_digits x y tail) (small xs) room)

theorem memory (v xs) :
    (finalMem v xs).data = heap (predict v xs).trace ∧
    (finalMem v xs).bump = 1024 + xs.length + size (predict v xs).trace := by
  rw [(charges v xs).2]
  match xs with
  | [] | [_] => exact ⟨rfl,rfl⟩
  | x::y::tail =>
    have long := has_digits x y tail
    simp only [finalMem,predict]
    generalize classify (x::y::tail) = k at *
    cases k <;> cases v <;> first | contradiction | exact ⟨rfl,rfl⟩

end ResultWasm
