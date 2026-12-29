import ExpressionCompiler.Emit

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def groups (a : Word) (j : Nat) : Nat → Bytes
  | 0 => [signGroup a]
  | n+1 => group a j :: groups a (j+7) n

theorem group_count (a : Word) (j n : Nat) : (groups a j n).length = n+1 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [groups,List.length_cons,ih]

theorem emit_groups {xs r i d p} {w : World} {ys} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (a : Word) (j n : Nat) (exactBits : j+7*n = 63)
    (ac : r 26 = some (a.sshiftRight j)) (stop : r 39 = some (word (p+n)))
    (pos : p = payload xs + ys.length) (room : ys.length+n ≤ 3*xs.size)
    (pay : n+1 ≤ w.fuel) :
    ∃ r' w', Path (live 12 r w) (live 1 r' w') ∧
      Keys xs r' i (d+1) (p+n+1) ∧ Buffer xs w'.heap (ys++groups a j n) ∧
      w'.fuel+(n+1) = w.fuel := by
  have small : xs.size ≤ 4096 := z.small
  induction n generalizing j ys w p r with
  | zero =>
    have endAt : j = 63 := by omega
    subst j
    have hp : p+0 ≤ 65536 := by unfold payload ptr base at pos;omega
    obtain ⟨u,e,c,v,_⟩ := emit_test (w := w) k stop hp (by omega) (by omega)
    rw [if_neg (by omega)] at e
    obtain ⟨r',f,t⟩ := close_literal (w := w.pay) c z a (v.trans ac) pos room
    refine ⟨r',_,(Path.single e).trans (.single f),t,?_,?_⟩
    · subst p; exact z.more room _
    change w.fuel-1+(0+1) = _
    omega
  | succ n ih =>
    have hp : p+(n+1) ≤ 65536 := by unfold payload ptr base at pos;omega
    obtain ⟨u,e,c,v,q⟩ := emit_test (w := w) k stop hp (by omega) (by omega)
    rw [if_pos (by omega)] at e
    obtain ⟨r₁,f,t,h,l⟩ := emit_byte (w := w.pay) c z (v.trans ac) pos (by omega)
    rw [first_group a (by omega)] at f
    rw [shr] at h
    rw [q,show p+(n+1) = p+1+n by omega] at l
    let w₁ := w.pay.store p (UInt8.ofBitVec (group a j))
    have fuel : w₁.fuel = w.fuel-1 := rfl
    have buf : Buffer xs w₁.heap (ys++[group a j]) := by
      unfold w₁;subst p
      exact z.more (by omega) _
    obtain ⟨r',w',reached,regs,mem,cost⟩ := ih (w := w₁) t buf (j+7)
      (by omega) h l (by simp [pos,Nat.add_assoc]) (by simp;omega) (by omega)
    refine ⟨r',w',(Path.single e).trans ((Path.single f).trans reached),?_,?_,by omega⟩
    · rwa [show p+(n+1) = p+1+n by omega]
    simpa [groups,List.append_assoc] using mem

end ExpressionCompiler
