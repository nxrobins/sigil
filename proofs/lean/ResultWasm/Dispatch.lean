import ResultWasm.Pair
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def afterPair (v r) := Frame.mk (seq [.set 6] (.block (dispatchTags v) .done))
  [seq [.i64 0,.ret]] r []

def emitTicks (x : Nat) : Tape :=
  [.quiet,.field x] ++ quiet 5 ++ [.alloc 1] ++ quiet 5 ++ [.write (x%256)] ++ quiet 14
def ignoreTicks (x : Nat) : Tape := [.quiet,.field x] ++ quiet 9

def dispatchTicks (send : Bool) (t x : Nat) : Tape :=
  let test := quiet 3 ++ [Signal.tag t] ++ quiet 8
  if send then (test ++ [.quiet]) ++ emitTicks x else (test ++ test) ++ (.quiet :: ignoreTicks x)

def packAt (p : Nat) (send : Bool) :=
  if send then scaled p 4294967296 + 1 else scaled 1024 4294967296

def after (a : Arena) (send : Bool) (x : Nat) := if send then a.output x else a

def packCode := seq [.i64 4294967296,.set 20,.get 15,.get 20,.mul,.set 19,
  .i64 1,.set 21,.get 19,.get 21,.add,.set 18,.get 18,.ret]

def storeTicks (x : Nat) : Tape :=
  [.quiet,.field x] ++ quiet 5 ++ [.alloc 1] ++ quiet 5 ++ [.write (x%256)]

theorem pack_return (o v xs l r a) (addr : r 15 ≤ 65536) :
    Path o v xs (.live ⟨packCode,l,r,[]⟩ [] a) (quiet 14)
      (.returned (scaled (r 15) 4294967296 + 1) a) := by
  have wide : scaled (r 15) 4294967296 < 2^64 := by rw [scaled_exact]; omega
  have word : scaled (r 15) 4294967296 + 1 < 2^64 := by rw [scaled_exact]; omega
  exact certified [scaled (r 15) 4294967296 < 2^64,scaled (r 15) 4294967296 + 1 < 2^64]
    rfl (by simp [Allowed,wide,word])

theorem send_output (o v xs l r) (a : Arena) (t x : Nat) (ptr : r 6 = a.bump)
    (ht : t < 2^32) (hv : x < 100) (room : a.bump + 13 ≤ 65536) :
    let m := a.recorded t x
    Path o v xs (.live ⟨outputByte,l,r,[]⟩ [] m) (emitTicks x)
      (.returned (packAt m.bump true) (after m true x)) := by
  let m := a.recorded t x
  have reserve : m.bump+1 ≤ 65536 := by change a.bump+12+1 ≤ _; omega
  have addr : m.bump < 2^32 := by omega
  have full : m.sealed := sealed_record ..
  have field := (fields (tag := t) (v := x) ht (by omega)).2
  let u := put (put (put r 11 x) 16 1) 15 m.bump
  have p : r 6 = m.ptr := ptr
  have step : Path o v xs (.live ⟨outputByte,l,r,[]⟩ [] m) (storeTicks x)
      (.live ⟨packCode,l,u,[]⟩ [] (m.output x)) := by
    exact certified [r 6+4 = m.ptr+4,unpack ((bytes (.record t x)).drop 4) = x,
      1 < 2^32,m.sealed,m.bump+1 ≤ 65536,m.bump < 2^32,m.bump < 2^32,m.bump = m.bump]
      rfl (by simp [Allowed,p,field,full,reserve,addr])
  exact step.join (pack_return o v xs l u _ (by change m.bump ≤ _; omega))

def secondTest (v) := testTag 23 24 25 (tests v).no
  (seq [.get 6,.field true,.set 22] (emptyResult 27 26)) (seq [.exitBlock])

def matchFrame (r p t y flag yes k labels) :=
  let u := put (put (put (put r 6 p) 12 t) 13 y) 14 flag
  Frame.mk (.branch yes .done k) labels u [flag]

def outer := [Script.done,seq [.i64 0,.ret]]

theorem first_tag (o v xs r) (a : Arena) (t x : Nat)
    (ht : t < 2^32) (tag : unpack ((bytes (.record t x)).take 4) = t) :
    let m := a.recorded t x
    let flag := (decide (t = (tests v).yes)).toNat
    Path o v xs (.live ((afterPair v r).push m.ptr) [] m)
      (quiet 3 ++ [.tag t] ++ quiet 8)
      (.live (matchFrame r m.ptr t (tests v).yes flag outputByte (secondTest v) outer) [] m) := by
  have y : (tests v).yes < 2^32 := by cases v <;> decide
  exact certified [a.bump = a.bump,unpack ((bytes (.record t x)).take 4) = t,
    t < 2^32,(tests v).yes < 2^32] rfl (by simp [Allowed,tag,ht,y])

def ignoreArm := seq [.get 6,.field true,.set 22] (emptyResult 27 26)

def missed (v r p t) := put (put (put (put r 6 p) 12 t) 13 (tests v).yes) 14 0

def lastFrame (u t n flag) :=
  let rest := put (put (put u 23 t) 24 n) 25 flag
  Frame.mk (.branch ignoreArm .done (seq [.exitBlock])) outer rest [flag]

theorem last_tag (o v xs r) (a : Arena) (t x : Nat)
    (ht : t < 2^32) (tag : unpack ((bytes (.record t x)).take 4) = t) :
    let m := a.recorded t x
    let flag := (decide (t = (tests v).no)).toNat
    Path o v xs
      (.live (matchFrame r m.ptr t (tests v).yes 0 outputByte (secondTest v) outer) [] m)
      (quiet 3 ++ [.tag t] ++ quiet 8)
      (.live (lastFrame (missed v r m.ptr t) t (tests v).no flag) [] m) := by
  have y : (tests v).no < 2^32 := by cases v <;> decide
  exact certified [a.bump = a.bump,unpack ((bytes (.record t x)).take 4) = t,
    t < 2^32,(tests v).no < 2^32] rfl (by simp [Allowed,tag,ht,y])

theorem ignore_output (o v xs) (r : Registers) (hr : r 0 = 1024) (a : Arena) (t x : Nat)
    (field : unpack ((bytes (.record t x)).drop 4) = x) :
    let m := a.recorded t x
    Path o v xs (.live (lastFrame (missed v r m.ptr t) t (tests v).no 1) [] m)
      (.quiet :: ignoreTicks x) (.returned (packAt m.bump false) (after m false x)) := by
  simp only [packAt,after,Bool.false_eq_true,if_false]
  have shift : scaled (r 0) 4294967296 < 2^64 := by rw [hr,scaled_exact]; omega
  rw [← hr]
  exact certified [a.bump+4 = a.bump+4,unpack ((bytes (.record t x)).drop 4) = x,
    scaled (r 0) 4294967296 < 2^64] rfl (by simp [Allowed,field,shift])

theorem dispatch (o v xs) (r : Registers) (hr : r 0 = 1024) (a : Arena)
    (t : Bool) (x : Nat) (hv : x < 100) (room : a.bump + 37 ≤ 65536) :
    let send := decide (t.toNat = (tests v).yes)
    let m := a.recorded t.toNat x
    Path o v xs (.live ((afterPair v r).push m.ptr) [] m) (dispatchTicks send t.toNat x)
      (.returned (packAt m.bump send) (after m send x)) := by
  have ht : t.toNat < 2^32 := by cases t <;> decide
  obtain ⟨tag,field⟩ := fields (tag := t.toNat) (v := x) ht (by omega)
  let m := a.recorded t.toNat x
  have first := first_tag o v xs r a t.toNat x ht tag
  dsimp only at first ⊢
  by_cases yes : t.toNat = (tests v).yes
  · rw [decide_eq_true yes] at first ⊢
    let u := put (put (put (put r 6 m.ptr) 12 t.toNat) 13 (tests v).yes) 14 1
    have chooseFirst : Path o v xs
        (.live (matchFrame r m.ptr t.toNat (tests v).yes 1 outputByte (secondTest v) outer) [] m)
        [.quiet] (.live ⟨outputByte,secondTest v :: outer,u,[]⟩ [] m) :=
      certified [] rfl (by simp [Allowed])
    exact (first.join chooseFirst).join
      (send_output o v xs _ u a t.toNat x rfl ht hv (by omega))
  rw [decide_eq_false yes] at first ⊢
  have alt : t.toNat = (tests v).no := by
    cases t <;> cases v <;> first | rfl | exact (yes rfl).elim
  have second := last_tag o v xs r a t.toNat x ht tag
  dsimp only at second
  rw [decide_eq_true alt] at second
  exact (first.join second).join (ignore_output o v xs r hr a t.toNat x field)

theorem dispatch_route (o v xs) (r : Registers) (hr : r 0 = 1024) (a : Arena)
    (k : Route) (long : k ≠ .short) (hv : k.payload < 100) (room : a.bump + 61 ≤ 65536) :
    let m := accumulated a k
    Path o v xs (.live ((afterPair v r).push m.ptr) [] m)
      (dispatchTicks (emitOn v k) k.valid.toNat k.payload)
      (.returned (packAt (a.bump+k.storage) (emitOn v k)) (after m (emitOn v k) k.payload)) := by
  have send : emitOn v k = decide (k.valid.toNat = (tests v).yes) := by
    cases k <;> cases v <;> first | rfl | contradiction
  rw [send]
  cases k with
  | short => contradiction
  | first e => exact dispatch o v xs r hr a false e hv (by omega)
  | second x e =>
    exact dispatch o v xs r hr (a.recorded 1 x) false e hv
      (by change a.bump + 12 + 37 ≤ _; omega)
  | both x y =>
    exact dispatch o v xs r hr ((a.recorded 1 x).recorded 1 y) true (x*10+y) hv
      (by change a.bump + 12 + 12 + 37 ≤ _; omega)

end ResultWasm
