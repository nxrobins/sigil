import ExpressionCompiler.Operator
import ExpressionCompiler.Residual

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Ready (xs : Array UInt8) (i d : Nat) (ys : Bytes) (r : Regs) (w : World) : Prop where
  keys : Keys xs r i d (payload xs + ys.length)
  buffer : Buffer xs w.heap ys
  depth : d ≤ i
  room : ys.length ≤ 3*i

def dispatch (x : Byte) : Nat := if x.toNat = 0 then 4 else 5

theorem fetch {xs i d ys r w} (a : Ready xs i d ys r w) {x : Byte} {rest : Bytes}
    (more : (bytes xs).drop i = x::rest) (pay : 1 ≤ w.fuel) :
    ∃ u v, Path (live 1 r w) (live (dispatch x) u v) ∧
      Tagged xs u (i+1) d (payload xs + ys.length) x.toNat ∧ Buffer xs v.heap ys ∧
      v.fuel+1 = w.fuel := by
  have sm : xs.size ≤ 4096 := a.buffer.small
  have get : (bytes xs)[i]? = some x := by
    rw [←Nat.add_zero i,←List.getElem?_drop,more];rfl
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  simp only [bytes,List.length_map,Array.length_toList] at hi
  obtain ⟨t,e,k⟩ := a.keys.loop (w := w) sm (by omega) (by omega)
  rw [if_pos hi] at e
  obtain ⟨u,f,l,xv⟩ := k.tag (w := w.pay) a.buffer get
  have dep := a.depth
  exact ⟨u,_,(Path.single e).trans (.single f),⟨l,xv,by omega,x.isLt⟩,
    a.buffer,show w.fuel-1+1 = w.fuel by omega⟩

theorem step_drop {a : Bytes} {i : Nat} {x : Byte} {rest : Bytes}
    (more : a.drop i = x::rest) : a.drop (i+1) = rest := by
  rw [←List.drop_drop,more];rfl

theorem bad_head {xs i d ys r w} {bs} (a : Ready xs i d ys r w)
    (malformed : BadHead bs) (more : (bytes xs).drop i = bs)
    (pos : i+bs.length = xs.size) (fuel : w.fuel = 1) :
    Returns (live 1 r w) bad := by
  cases malformed with
  | short tail h =>
    obtain ⟨u,v,e,t,z,pay⟩ := fetch a more (by omega)
    rw [List.length_cons] at pos
    exact Returns.before e (truncated t.keys z (by omega) (by omega) (by omega))
  | unknown x tail gt =>
    obtain ⟨u,v,e,t,z,pay⟩ := fetch a more (by omega)
    rw [dispatch,if_neg (by omega)] at e
    exact Returns.before e (unknown t z gt (by omega))

theorem under {xs i d ys r w} {x : Byte} {rest} (a : Ready xs i d ys r w)
    (more : (bytes xs).drop i = x::rest) (nz : x.toNat ≠ 0)
    (low : d = 0 ∨ (d = 1 ∧ 3 ≤ x.toNat)) (fuel : w.fuel = 1) :
    Returns (live 1 r w) bad := by
  obtain ⟨u,v,e,t,z,pay⟩ := fetch a more (by omega)
  rw [dispatch,if_neg nz] at e
  exact Returns.before e (underflow t z low (by omega))

theorem missing {xs i d ys r w} {op : Token} {tail} (a : Ready xs i d ys r w)
    (more : (bytes xs).drop i = op.bytes ++ tail) (no : advance d op = none)
    (fuel : w.fuel = 1) : Returns (live 1 r w) bad := by
  match d,op with
  | 0,.one o => cases o <;> exact under a more (by decide) (.inl rfl) fuel
  | 0,.two o => cases o <;> exact under a more (by decide) (.inl rfl) fuel
  | 1,.two o => cases o <;> exact under a more (by decide) (.inr ⟨rfl,by decide⟩) fuel
  | _,.lit _ | _+1,.one _ | _+2,.two _ => simp [advance] at no

end ExpressionCompiler
