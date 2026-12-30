import Fallible.Callees

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem actual_pair (xs : Input) (a b : Byte) (tail : Input) (p : Nat) :
    let k := classify (a::b::tail)
    helpers xs .pair [.scalar a.val,.scalar b.val] p = some ⟨work k,resultCell p k⟩ := by
  dsimp only [classify]
  change prepend [.pay .digit]
    (answerCall p (leaves xs .digit [.scalar a.val] p) _) = _
  rw [digit_case]
  by_cases x : decimal a.val
  · simp only [x, if_true]
    change prepend [.pay .digit] (prepend [.pay .record,.record 1 (a.val - 48)]
      (prepend [.tag 1] (prepend [.field (a.val-48)] (prepend [.pay .digit]
        (answerCall (p+12) (leaves xs .digit [.scalar b.val] (p+12)) _))))) = _
    rw [digit_case]
    by_cases y : decimal b.val
    · simp only [y,if_true]
      rfl
    simp only [y,if_false]
    rfl
  simp only [x,if_false]
  rfl

theorem lexical_digit (p x) : ascii.run p x =
    if decimal x then ⟨[.pay .digit,.pay .record,.record 1 (x-48)],.pass (x-48)⟩
    else ⟨[.pay .digit,.pay .record,.record 0 (errorCode x)],.stop p (errorCode x)⟩ := by
  by_cases l : x < 48
  · have n : ¬ decimal x := fun h => Nat.not_lt.mpr h.1 l
    simp only [Scan.run,ascii,l,n,if_false,if_true,errorCode]
    rfl
  by_cases r : x > 57
  · have n : ¬ decimal x := fun h => Nat.not_lt.mpr h.2 r
    simp only [Scan.run,ascii,l,r,n,if_false,if_true,errorCode]
    rfl
  have yes : decimal x := ⟨by omega,by omega⟩
  simp only [Scan.run,ascii,l,r,yes,if_false,if_true]
  rfl

theorem lexical_pair (a b : Byte) (tail : Input) :
    let k := classify (a::b::tail)
    typedPair ascii 10 a.val b.val = ⟨work k,k.exit⟩ := by
  by_cases x : decimal a.val <;> by_cases y : decimal b.val <;>
    simp only [typedPair,lexical_digit,classify,x,y,if_true,if_false] <;> rfl

end Fallible
