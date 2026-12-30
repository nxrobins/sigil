import ExpressionCompiler.Dispatch

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem writable_store (w : World) (p v a) :
    (w.store p v).heap.writable a = w.heap.writable a := rfl

theorem unary_start {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i d p tag)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length+3 ≤ 3*xs.size) :
    ∃ r', tick writer true (live 18 r w) =
      live (if tag = 1 then 20 else 21) r' ((w.store p 66).store (p+1) 127) ∧
      Keys xs r' i d p := by
  have k := t.keys
  obtain ⟨addr,allow⟩ := z.addr pos (by omega)
  have m : Buffer xs (w.store p 66).heap (ys++[66]) := by subst p;exact z.more (by omega) _
  obtain ⟨a,b⟩ := m.addr (p := p+1) (by simp [pos,Nat.add_assoc]) (by simp;omega)
  have add : word p + 1 = word (p+1) := plus p 1
  have sm := t.width
  have br : (if (if word tag = 1 then (1 : Word) else 0) = 0 then 21 else 20) =
      (if tag = 1 then 20 else 21) := equal (by omega : tag ≤ 65536) (by decide : 1 ≤ 65536) _ _
  change ∃ r', unitStep _ true writer18 = _ ∧ _
  rw [writable_store] at b
  air_step [writer18,k.pc,addr,allow,add,a,writable_store,b,t.code,br]
  exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩

theorem unary_end {xs r i d p} {w : World} {ys} (k : Keys xs r i d p)
    (z : Buffer xs w.heap (ys++[66,127])) (pos : p = payload xs + ys.length)
    (room : ys.length+3 ≤ 3*xs.size) (tag : Nat) :
    ∃ r', tick writer true (live (if tag = 1 then 20 else 21) r w) =
      live 22 r' (w.store (p+2) (UInt8.ofBitVec (if tag = 1 then 126 else 133))) ∧
      Keys xs r' i d p := by
  obtain ⟨addr,allow⟩ := z.addr (p := p+2) (by simp [pos,Nat.add_assoc]) (by simp;omega)
  have add : word p + 2 = word (p+2) := plus p 2
  by_cases eq : tag = 1
  · rw [if_pos eq,if_pos eq]
    change ∃ r', unitStep _ true writer20 = _ ∧ _
    air_step [writer20,k.pc,addr,allow,add]
    exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩
  rw [if_neg eq,if_neg eq]
  change ∃ r', unitStep _ true writer21 = _ ∧ _
  air_step [writer21,k.pc,addr,allow,add]
  exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩

theorem unary_op {xs r i d p tag} {w : World} {ys} (t : Tagged xs r i d p tag)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length+3 ≤ 3*xs.size) :
    Next (live 18 r w) xs ys i d 0 [66,127,if tag = 1 then 126 else 133] := by
  obtain ⟨a,e,k⟩ := unary_start (w := w) t z pos room
  obtain ⟨b,f,l⟩ := unary_end (w := stores w p [66,127]) k
    (z.push _ pos (by change ys.length+2 ≤ _;omega)) pos room tag
  let w' := stores w p [66,127,if tag = 1 then 126 else 133]
  have endRun : ∃ c, tick writer true (live 22 b w') = live 1 c w' ∧ Keys xs c i d (p+3) := by
    have add : word p + 3 = word (p+3) := plus p 3
    change ∃ c, unitStep _ true writer22 = _ ∧ _
    air_step [writer22,l.pc,add]
    exact ⟨_,rfl,l.b,l.n,l.a,l.bad,l.pos,l.depth,rfl⟩
  obtain ⟨c,g,j⟩ := endRun
  refine ⟨c,w',(Path.single e).trans ((Path.single f).trans (.single g)),?_,
    z.push _ pos (by change ys.length+3 ≤ _;omega),rfl⟩
  simpa [pos,Nat.add_assoc] using j

end ExpressionCompiler
