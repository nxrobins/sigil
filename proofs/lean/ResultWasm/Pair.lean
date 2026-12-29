import ResultWasm.Digit
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def beforeDigit : Tape := [.quiet,.pay,.quiet,.quiet]
def inspectTag (t : Nat) : Tape := [.quiet,.quiet,.tag t,.quiet,.quiet]
def stopTicks (x : Nat) := beforeDigit ++ digitTicks x ++ inspectTag 0 ++ quiet 2
def passTicks (x : Nat) :=
  beforeDigit ++ digitTicks x ++ inspectTag 1 ++ [.quiet,.quiet,.field (x-48),.quiet]

def suspended (ptr value k r) :=
  let test := Script.whenTrue (seq [.get ptr,.ret]) (seq [.get ptr,.field false,.set value] k)
  Frame.mk (seq [.set ptr,.get ptr,.tag,.eqz] test) [] r []

def tryState (o i p w k r c cs a) :=
  State.live ⟨propagate o i p w k,[],r,[]⟩ (c::cs) a

theorem request (o v xs) (x : Byte) (i p w k r c cs a) (hx : r i = x.val)
    (room : a.bump + 12 ≤ 65536) (sealed : a.sealed) :
    Path o v xs (tryState o i p w k r c cs a) (beforeDigit ++ digitTicks x.val)
      (.live ((suspended p w k r).push a.bump) (c::cs)
        (a.recorded (tagOf x.val) (valOf x.val))) := by
  have beginCall : Path o v xs (tryState o i p w k r c cs a) beforeDigit
      (digitState o v (r i) (suspended p w k r) (c::cs) a) := by
    cases o <;> exact certified [] rfl (by simp [Allowed])
  rw [hx] at beginCall
  exact beginCall.join (digit o v xs x _ _ a room sealed)

theorem stop (o v xs) (x : Byte) (i p w k r c cs a) (hx : r i = x.val)
    (room : a.bump + 12 ≤ 65536) (sealed : a.sealed) (bad : ¬decimal x.val) :
    Path o v xs (tryState o i p w k r c cs a) (stopTicks x.val)
      (.live (c.push a.bump) cs (a.recorded 0 (errorCode x.val))) := by
  have h := request o v xs x i p w k r c cs a hx room sealed
  simp only [tagOf,valOf,bad,decide_false,Bool.toNat_false,if_false] at h
  unfold stopTicks
  rw [List.append_assoc _ (inspectTag 0)]
  apply h.join
  have bytesOk := (fields (tag := 0) (v := errorCode x.val) (by decide)
    (by unfold errorCode; split <;> decide)).1
  rw [show c.push a.bump = c.push (put r p a.bump p) by simp [put]]
  exact certified [put r p a.bump p = a.bump,unpack ((bytes (.record 0 (errorCode x.val))).take 4) = 0,0 < 2^32]
    rfl (by simp [Allowed,bytesOk,put])

theorem pass (o v xs) (x : Byte) (i p w k r c cs a) (hx : r i = x.val)
    (room : a.bump + 12 ≤ 65536) (sealed : a.sealed) (ok : decimal x.val) :
    Path o v xs (tryState o i p w k r c cs a) (passTicks x.val)
      (.live ⟨k,[],put (put r p a.bump) w (x.val-48),[]⟩ (c::cs)
        (a.recorded 1 (x.val-48))) := by
  have h := request o v xs x i p w k r c cs a hx room sealed
  simp only [tagOf,valOf,ok,decide_true,Bool.toNat_true,if_true] at h
  unfold passTicks
  rw [List.append_assoc _ (inspectTag 1)]
  apply h.join
  have bytesOk := fields (tag := 1) (v := x.val-48) (by decide) (by omega)
  exact certified [put r p a.bump p = a.bump,unpack ((bytes (.record 1 (x.val-48))).take 4) = 1,1 < 2^32,
    put r p a.bump p + 4 = a.bump+4,unpack ((bytes (.record 1 (x.val-48))).drop 4) = x.val-48]
    rfl (by simp [Allowed,bytesOk,put])

def combineTicks (x y : Nat) := beforeDigit ++ quiet 15 ++ buildTicks 1 (x*10+y)

theorem combine_pair (o v xs) (r : Registers) (c cs) (a : Arena)
    (room : a.bump + 12 ≤ 65536) (sealed : a.sealed) (hi : r 2 < 10) (lo : r 4 < 10) :
    Path o v xs (.live ⟨combine o,[],r,[]⟩ (c::cs) a) (combineTicks (r 2) (r 4))
      (.live (c.push a.bump) cs (a.recorded 1 (r 2*10+r 4))) := by
  have mul : scaled (r 2) 10 < 2^64 := by rw [scaled_exact]; omega
  have sum : scaled (r 2) 10 + r 4 < 2^64 := by rw [scaled_exact]; omega
  refine certified [scaled (r 2) 10 < 2^64,scaled (r 2) 10 + r 4 < 2^64,
      a.sealed,a.bump + 12 ≤ 65536,a.bump = a.bump,1 < 2^32,
      a.bump+4 = a.bump+4,scaled (r 2) 10 + r 4 < 2^64]
    (by cases o <;> rfl) (by simp [Allowed,mul,sum,sealed,room])

def pairTicks (x y : Nat) :=
  if decimal x then
    if decimal y then passTicks x ++ passTicks y ++ combineTicks (x-48) (y-48)
    else passTicks x ++ stopTicks y
  else stopTicks x

def accumulated (a : Arena) : Route → Arena
  | .short => a
  | .first e => a.recorded 0 e
  | .second x e => (a.recorded 1 x).recorded 0 e
  | .both x y => ((a.recorded 1 x).recorded 1 y).recorded 1 (x*10+y)

theorem pair (o v xs) (x y : Byte) (tail : Input) (c cs) (a : Arena)
    (room : a.bump + 36 ≤ 65536) (sealed : a.sealed) :
    let mem := accumulated a (classify (x::y::tail))
    Path o v xs (.live (beginFn o v .pair [x.val,y.val]) (c::cs) a)
      (pairTicks x.val y.val) (.live (c.push mem.ptr) cs mem) := by
  let next := propagate o 1 5 4 (combine o)
  let r := regs [x.val,y.val]
  have enough : a.bump + 12 ≤ 65536 := by omega
  simp only [classify,pairTicks]
  by_cases h : decimal x.val
  · have first := pass o v xs x 0 3 2 next r c cs a rfl enough sealed h
    let mid := a.recorded 1 (x.val-48)
    let r' := put (put r 3 a.bump) 2 (x.val-48)
    have room' : mid.bump + 12 ≤ 65536 := by change a.bump + 12 + 12 ≤ _; omega
    by_cases j : decimal y.val
    · simp only [h,j,if_true]
      have second := pass o v xs y 1 5 4 (combine o) r' c cs mid rfl room' (sealed_record ..) j
      apply (first.join second).join
      exact combine_pair o v xs (put (put r' 5 mid.bump) 4 (y.val-48)) c cs _
        (by change a.bump+12+12+12 ≤ _; omega) (sealed_record ..)
        (by change x.val-48 < 10; unfold decimal at h; omega)
        (by change y.val-48 < 10; unfold decimal at j; omega)
    simp only [h,j,if_true,if_false]
    exact first.join (stop o v xs y 1 5 4 (combine o) r' c cs mid rfl room' (sealed_record ..) j)
  simp only [h,if_false]
  exact stop o v xs x 0 3 2 next r c cs a rfl enough sealed h

end ResultWasm
