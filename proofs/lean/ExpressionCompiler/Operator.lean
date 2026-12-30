import ExpressionCompiler.Unary
import ExpressionCompiler.Binary

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem nonempty {xs r i d p tag} (t : Tagged xs r i (d+1) p tag) (w : World) :
    ∃ r', Path (live 5 r w) (live (if tag < 3 then 18 else 19) r' w) ∧
      Tagged xs r' i (d+1) p tag := by
  obtain ⟨u,e,k⟩ := t.at5 w
  rw [if_neg (by omega)] at e
  obtain ⟨v,f,l⟩ := k.at17 w
  have skip : Path (live 16 u w) (live 17 u w) := .single rfl
  exact ⟨v,(Path.single e).trans (skip.trans (.single f)),l⟩

theorem two {xs r i d p tag} (t : Tagged xs r i (d+2) p tag)
    (hi : 3 ≤ tag) (w : World) :
    ∃ r', Path (live 5 r w) (live 25 r' w) ∧ Tagged xs r' i (d+2) p tag := by
  obtain ⟨u,e,k⟩ := nonempty t w
  rw [if_neg (by omega)] at e
  obtain ⟨v,f,l⟩ := k.at19 w
  rw [if_neg (by omega)] at f
  have skip : Path (live 24 v w) (live 25 v w) := .single rfl
  exact ⟨v,e.trans ((Path.single f).trans skip),l⟩

theorem underflow {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i d p tag)
    (z : Buffer xs w.heap ys) (short : d = 0 ∨ (d = 1 ∧ 3 ≤ tag))
    (paid : w.fuel = 0) : Returns (live 5 r w) bad := by
  rcases short with rfl|⟨rfl,hi⟩
  · obtain ⟨u,e,k⟩ := t.at5 w
    rw [if_pos rfl] at e
    exact Returns.before (.single e) (error z k.keys paid rfl)
  obtain ⟨u,e,k⟩ := nonempty (d := 0) t w
  rw [if_neg (by omega)] at e
  obtain ⟨v,f,l⟩ := k.at19 w
  rw [if_pos (by decide)] at f
  exact Returns.before (e.trans (.single f)) (error z l.keys paid rfl)

theorem unknown {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i d p tag)
    (z : Buffer xs w.heap ys) (hi : 8 < tag) (paid : w.fuel = 0) :
    Returns (live 5 r w) bad := by
  match d with
  | 0 => exact underflow t z (.inl rfl) paid
  | 1 => exact underflow t z (.inr ⟨rfl,by omega⟩) paid
  | _+2 =>
    obtain ⟨u,e,k⟩ := two t (by omega) w
    obtain ⟨v,f,l⟩ := k.at25 w
    rw [if_neg (by omega)] at f
    obtain ⟨b,g,m⟩ := l.at27 w
    rw [if_pos hi] at g
    exact Returns.before (e.trans ((Path.single f).trans (.single g))) (error z m.keys paid rfl)

theorem one_valid {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i (d+1) p tag)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length+3 ≤ 3*xs.size) (lo : tag < 3) :
    Next (live 5 r w) xs ys i (d+1) 0 [66,127,if tag = 1 then 126 else 133] := by
  obtain ⟨u,e,k⟩ := nonempty t w
  rw [if_pos lo] at e
  obtain ⟨r',w',f,key,m⟩ := unary_op (w := w) k z pos room
  exact ⟨r',w',e.trans f,key,m⟩

theorem two_valid {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i (d+2) p tag)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length+1 ≤ 3*xs.size) (lo : 3 ≤ tag) (hi : tag ≤ 8) :
    Next (live 5 r w) xs ys i (d+1) 0 [opcode tag] := by
  obtain ⟨u,e,k⟩ := two t lo w
  obtain ⟨r',w',f,key,m⟩ := binary_op (w := w) k z pos room hi
  exact ⟨r',w',e.trans f,key,m⟩

end ExpressionCompiler
