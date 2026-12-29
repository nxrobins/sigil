import ExpressionCompiler.Residual

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- An error can cost more than any successful compilation. Keep all
-- literals on the stack, then negate only the last. The height is wrong.
def stack : Nat → Bytes
  | 0 => [1]
  | n+1 => (Token.lit 0).bytes ++ stack n

theorem stack_length (n) : (stack n).length = 9*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stack,List.length_append,ih,show (Token.lit 0).bytes.length = 9 from rfl]
    omega

theorem stack_price (n d c : Nat) (time : n+1 ≤ c) (more : 0 < n+d) :
    bill c (stack n) d = 20*n+2 := by
  induction n generalizing c d with
  | zero =>
    cases c with
    | zero => omega
    | succ c =>
      cases d with
      | zero => omega
      | succ d =>
        cases c <;> rfl
  | succ n ih =>
    cases c with
    | zero => omega
    | succ c =>
      rw [stack,bill,head_ok]
      change 20 + bill c (stack n) (d+1) = _
      rw [ih _ _ (by omega) (by omega)]
      omega

theorem stack_bad (n d : Nat) (ys : Bytes) (extra : 1 < n+d) :
    resume (stack n) d ys = bad := by
  induction n generalizing d ys with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      have h : advance (d+1) (.one .neg) = some (d+1) := rfl
      change resume ((Token.one .neg).bytes ++ []) _ _ = _
      rw [resume_more h,last,if_neg (by omega)]
  | succ n ih =>
    have h : advance d (.lit 0) = some (d+1) := rfl
    rw [stack,resume_more h,ih _ _ (by omega)]

theorem sharp : (stack 455).length = 4096 ∧ fee (stack 455) = 9102 ∧
    compile (stack 455) = bad := by
  have len := stack_length 455
  refine ⟨len,?_,?_⟩
  · rw [fee,len,stack_price _ _ _ (by decide) (by decide)]
  rw [←original]
  exact stack_bad _ _ _ (by decide)

end ExpressionCompiler
