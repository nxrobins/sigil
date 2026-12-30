import ExpressionCompiler.Read
import ExpressionCompiler.Groups

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- After the outer loop has paid and fetched a tag, these are the
-- remaining obligations before the next encounter with block 1.
def Next (s : State) (xs : Array UInt8) (ys : Bytes) (i d cost : Nat) (out : Bytes) :=
  ∃ r' w', Path s (live 1 r' w') ∧
    Keys xs r' i d (payload xs + (ys++out).length) ∧ Buffer xs w'.heap (ys++out) ∧
    w'.fuel+cost = s.world.fuel

theorem literal {xs r i d p} {w : World} {ys tail} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (a : Word)
    (pos : p = payload xs + ys.length) (room : ys.length+11 ≤ 3*xs.size)
    (space : i+8 ≤ xs.size) (rest : (bytes xs).drop i = little a ++ tail)
    (pay : 19 ≤ w.fuel) :
    Next (live 4 r w) xs ys (i+8) (d+1) 19 (chunk (.lit a)) := by
  obtain ⟨u,e,l,v,j⟩ := enter_literal (w := w) k z.small space
  obtain ⟨b,t,path,keys,acc,heap,cost⟩ := backward (w := w) (tail := tail) l z (little a) []
    j v space (by simpa using rest) (show 8+1 ≤ w.fuel by omega)
  rw [List.append_nil,collected_literal] at acc
  change t.fuel + (8+1) = _ at cost
  have m : Buffer xs t.heap ys := heap.symm ▸ z
  obtain ⟨f,g,km,aa,stop⟩ := opener (w := t) keys m acc pos (by omega)
  have buf : Buffer xs (t.store p 66).heap (ys++[66]) := by
    subst p
    exact m.more (by omega) 66
  obtain ⟨r',w',run,regs,data,paid⟩ := emit_groups (w := t.store p 66) km buf a 0 9
    rfl (by rw [BitVec.sshiftRight_zero];exact aa) stop (by simp [pos,Nat.add_assoc])
    (by simp;omega) (show 9+1 ≤ t.fuel by omega)
  refine ⟨r',w',e.trans (path.trans ((Path.single g).trans run)),?_,?_,?_⟩
  · have len : (chunk (.lit a)).length = 11 := rfl
    rwa [List.length_append,len,show payload xs + (ys.length+11) = p+1+9+1 by omega]
  · rw [List.append_assoc] at data;exact data
  change w'.fuel+(9+1) = t.fuel at paid
  change w'.fuel+19 = w.fuel
  omega

theorem truncated {xs r i d p} {w : World} {ys} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (hi : i ≤ xs.size) (short : xs.size < i+8)
    (paid : w.fuel = 0) : Returns (live 4 r w) bad := by
  have small : xs.size ≤ 4096 := z.small
  have test := lt (by omega : xs.size ≤ 65536) (by omega) short
  have add : word i + 8 = word (i+8) := plus i 8
  have br : (if (if (word xs.size).slt (word (i+8)) then (1 : Word) else 0) = 0
      then 7 else 6) = 6 := by rw [test]; decide
  suffices ∃ r', unitStep (live 4 r w) true writer4 = live 6 r' w ∧ Keys xs r' i d p by
    obtain ⟨u,e,j⟩ := this
    exact Returns.before (.single e) (error z j paid rfl)
  air_step [writer4,k.pos,k.n,add,br]
  exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩

end ExpressionCompiler
