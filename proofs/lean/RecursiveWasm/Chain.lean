import RecursiveWasm.Descent

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def won (i d : Nat) : Nat → Tape
  | 0 => leafTicks d (8+i) (flag i 0)
  | x+1 => descent d (1-i) x ++ won (1-i) (d+1) x ++ ascent d (8+i) (flag i (x+1))

def lost (i d x : Nat) : Nat → Tape
  | 0 => failed d
  | b+1 => descent d (1-i) (x-1) ++ lost (1-i) (d+1) (x-1) b

def outstanding (i x : Nat) (r : Callers) : Nat → Callers
  | 0 => r
  | b+1 => outstanding (1-i) (x-1) (suspended i (x-1)::r) b

theorem flag_small (i x) : flag i x < 2^64 := by unfold flag; split <;> decide

theorem wins (p i x) (hi : i < 2) (hx : x < 256)
    (c : SavedFrame) (id : c.target = 8+i) (r b) :
    Follows fromAIR p (inside i x (c::r) (b+x)) (won i (depth r) x)
      (leaveTo c r (flag i x) b) := by
  induction x generalizing i c r with
  | zero => rw [won,←id]; exact leaf_run p i hi c r b
  | succ x ih =>
    have sub := ih (1-i) (by omega) (by omega) (suspended i x) rfl (c::r)
    have back := ascend p i hi x c r b (flag (1-i) x) (flag_small _ _)
    have full := ((descend p i hi x hx c r (b+x)).join sub).join back
    rw [alternate hi,id] at full
    exact full

def blockedAt (i x : Nat) : Nat → Frame
  | 0 => waiting i (x-1)
  | b+1 => blockedAt (1-i) (x-1) b

theorem loses (p i x b) (hi : i < 2) (hx : x < 256) (low : b < x) (c r) :
    Follows fromAIR p (inside i x (c::r) b) (lost i (depth r) x b)
      (.exhausted (outstanding i x (c::r) b) (blockedAt i x b)) := by
  induction b generalizing i x c r with
  | zero =>
    cases x with
    | zero => omega
    | succ x => exact denied p i hi x hx c r
  | succ b ih =>
    cases x with
    | zero => omega
    | succ x =>
      exact (descend p i hi x hx c r b).join (ih (1-i) x (by omega) (by omega) (by omega)
        (suspended i x) (c::r))

theorem won_length (i d x) : (won i d x).length = 12+21*x := by
  induction x generalizing i d with
  | zero => rfl
  | succ x ih =>
    simp [won,descent,ascent,quiet,ih]
    omega

theorem lost_length (i d x b) : (lost i d x b).length = 16+18*b := by
  induction b generalizing i d x with
  | zero => rfl
  | succ b ih =>
    simp [lost,descent,quiet,ih]
    omega

theorem open_depth (i x r b) : (outstanding i x r b).length = r.length+b := by
  induction b generalizing i x r with
  | zero => rfl
  | succ b ih => simp [outstanding,ih]; omega
end RecursiveWasm
