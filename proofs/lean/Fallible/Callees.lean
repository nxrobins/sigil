import Fallible.Machine

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem identity_leaf (xs n p) :
    leaves xs .identity [.scalar n] p = some ⟨[],.scalar n⟩ := by rfl

def make (p t x : Nat) : Answer :=
  ⟨[.pay .record,.record t x],.ref p t x⟩

def digitAnswer (x p : Nat) : Answer :=
  if x < 48 then make p 0 1 else
  if x > 57 then make p 0 2 else make p 1 (x-48)

def firstRegs (x : Nat) :=
  assign (assign (locals [.scalar x]) 2 (.scalar 48)) 1 (.scalar (if x < 48 then 1 else 0))

def secondRegs (x : Nat) :=
  assign (assign (firstRegs x) 7 (.scalar 57)) 6 (.scalar (if x > 57 then 1 else 0))

theorem digit_leaf (xs x p) :
    leaves xs .digit [.scalar x] p = some (digitAnswer x p) := by
  change walk xs digitFn (fun _ _ _ => none) 4
      (if (if x < 48 then 1 else 0) = 0 then 2 else 1) (firstRegs x) p = _
  by_cases a : x < 48
  · simp only [a, if_true, digitAnswer]
    rfl
  simp only [a, if_false, digitAnswer]
  change walk xs digitFn (fun _ _ _ => none) 3
      (if (if x > 57 then 1 else 0) = 0 then 4 else 3) (secondRegs x) p = _
  by_cases b : x > 57
  · simp only [b, if_true] <;> rfl
  simp only [b, if_false] <;> rfl

def resultCell (p : Nat) : Route → Value
  | .short => .scalar 0
  | .first e => .ref p 0 e
  | .second _ e => .ref (p+12) 0 e
  | .both a b => .ref (p+24) 1 (a*10+b)

def firstStop (e : Nat) : Trace :=
  [.pay .digit,.pay .record,.record 0 e,.tag 0]

def passed (v : Nat) : Trace :=
  [.pay .digit,.pay .record,.record 1 v,.tag 1,.field v]

def work : Route → Trace
  | .short => []
  | .first e => firstStop e
  | .second a e => passed a ++ firstStop e
  | .both a b => passed a ++ passed b ++ [.pay .identity,.pay .record,.record 1 (a*10+b)]

theorem paid_bytes (r) : size (work r) = r.storage := by cases r <;> rfl

theorem digit_case (xs x p) :
    leaves xs .digit [.scalar x] p = some
      (if decimal x then make p 1 (x-48) else make p 0 (errorCode x)) := by
  rw [digit_leaf,digitAnswer]
  simp only [decimal,errorCode]
  (repeat' split) <;> first | rfl | omega

end Fallible
