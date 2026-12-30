import ExpressionCompiler.Dispatch

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def opcode (tag : Nat) := BitVec.ofNat 8 (tag + if tag < 6 then 121 else 125)

theorem binary_store {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i d p tag)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length+1 ≤ 3*xs.size) (ok : tag ≤ 8) :
    ∃ r', Path (live 25 r w) (live 28 r' (w.store p (UInt8.ofBitVec (opcode tag)))) ∧
      Keys xs r' i d p := by
  obtain ⟨addr,allow⟩ := z.addr pos (by omega)
  obtain ⟨u,e,j⟩ := t.at25 w
  unfold opcode
  by_cases lo : tag < 6
  · rw [if_pos lo] at e ⊢
    have k := j.keys
    have enc : UInt8.ofNat (word tag + 121).toNat = UInt8.ofBitVec (BitVec.ofNat 8 (tag+121)) := by
      rw [show word tag + 121 = word (tag+121) from plus tag 121,value (by omega)]
      rfl
    suffices ∃ v, unitStep (live 26 u w) true writer26 =
        live 28 v (w.store p (UInt8.ofBitVec (BitVec.ofNat 8 (tag+121)))) ∧ Keys xs v i d p by
      obtain ⟨v,f,key⟩ := this
      exact ⟨v,(Path.single e).trans (.single f),key⟩
    air_step [writer26,j.code,k.pc,addr,allow,enc]
    exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩
  rw [if_neg lo] at e ⊢
  obtain ⟨v,f,l⟩ := j.at27 w
  rw [if_neg (by omega)] at f
  have k := l.keys
  have enc : UInt8.ofNat (word tag + 125).toNat = UInt8.ofBitVec (BitVec.ofNat 8 (tag+125)) := by
    rw [show word tag + 125 = word (tag+125) from plus tag 125,value (by omega)]
    rfl
  suffices ∃ q, unitStep (live 30 v w) true writer30 =
      live 28 q (w.store p (UInt8.ofBitVec (BitVec.ofNat 8 (tag+125)))) ∧ Keys xs q i d p by
    obtain ⟨q,g,key⟩ := this
    exact ⟨q,(Path.single e).trans ((Path.single f).trans (.single g)),key⟩
  air_step [writer30,l.code,k.pc,addr,allow,enc]
  exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩

theorem binary_op {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i (d+1) p tag)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length+1 ≤ 3*xs.size) (ok : tag ≤ 8) :
    Next (live 25 r w) xs ys i d 0 [opcode tag] := by
  obtain ⟨u,e,k⟩ := binary_store (w := w) t z pos room ok
  let w' := w.store p (UInt8.ofBitVec (opcode tag))
  have back : ∃ v, unitStep (live 28 u w') true writer28 =
      live 1 v w' ∧ Keys xs v i d (p+1) := by
    have add : word p + 1 = word (p+1) := plus p 1
    air_step [writer28,k.depth,k.pc,previous,add]
    exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,rfl,rfl⟩
  obtain ⟨v,f,l⟩ := back
  refine ⟨v,w',e.trans (.single f),?_,z.push [opcode tag] pos (by simp;omega),rfl⟩
  simpa [pos,Nat.add_assoc] using l

end ExpressionCompiler
