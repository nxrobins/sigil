import ExpressionCompiler.Trailer

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def sealedWorld (w : World) (p n : Nat) :=
  (stores w p (prefixBytes n)).store (p+36+n) 11

theorem run_31 (r w) :
    tick writer true (live 31 r w) = finish (writer31.ops.foldl exec (live 31 r w)) (.ret 250) :=
  rfl

theorem header {xs r i d p} {w : World} {ys} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length ≤ 3*xs.size) :
    ∃ u, let pack := finishWord (ptr xs) (ys.length+37)
         let last := sealedWorld w (ptr xs) ys.length
         tick writer true (live 31 r w) = ⟨.done pack,u,last.send pack⟩ := by
  have h : xs.size ≤ 4096 := z.small
  have limit : w.heap.top ≤ 65536 := by rw [z.top]; unfold ptr base;omega
  have space : ptr xs+36+ys.length < w.heap.top := by rw [z.top];omega
  obtain ⟨u,e,b,c⟩ := fixed_all (w := w) (j := 92) (offset := 0) declarations (by decide)
    k.a (by rw [z.floor];omega) (show ptr xs+0+30 ≤ w.heap.top by omega) limit
  have same := layout w (ptr xs) declarations
  have pc : u 15 = some (word (ptr xs+36+ys.length)) := by rw [c,k.pc,pos,payload]
  obtain ⟨v,last⟩ := complete_fields (w := stores w (ptr xs) declarations)
    (b.trans k.a) pc (same.1.trans z.floor) (by omega) (by omega)
  refine ⟨v,?_⟩
  dsimp only [sealedWorld,prefixBytes]
  rw [run_31,header_ops,List.foldl_append,e,stores_append]
  exact last

theorem seal_content {xs ys} {w : World} (z : Buffer xs w.heap ys)
    (room : ys.length ≤ 3*xs.size) :
    region (sealedWorld w (ptr xs) ys.length).heap (ptr xs) (frame ys) := by
  have width : (prefixBytes ys.length).length = 36 := rfl
  have fit : ptr xs+36+ys.length < w.heap.top := by rw [z.top];omega
  have startAt : base ≤ ptr xs := Nat.le_add_right _ _
  have same := layout w (ptr xs) (prefixBytes ys.length)
  let u := stores w (ptr xs) (prefixBytes ys.length)
  have keep : region u.heap (ptr xs+36) ys :=
    preserves z.data _ (.inr (by rw [width,payload];omega))
  have init : region u.heap (ptr xs) (prefixBytes ys.length) :=
    contains startAt (by omega)
  rw [framed_as,sealedWorld]
  refine region_append (region_preserve init (.inr (by omega))) ?_
  rw [width]
  exact region_append (region_preserve keep (.inr (Nat.le_refl _)))
    (region_write (by omega) (by omega))

theorem completed {s : State} {w : World} {u : Regs} {p : Nat} {ys : Bytes}
    (done : tick writer true s =
      ⟨.done (finishWord p (ys.length+37)),u,w.send (finishWord p (ys.length+37))⟩)
    (zero : w.fuel = 0) (fits : p+(ys.length+37) ≤ 65536)
    (mem : region w.heap p (frame ys)) : Returns s (frame ys) := by
  refine ⟨_,.single done,zero,?_⟩
  exact extract (p := p) (n := ys.length+37) fits (framed_length ys) mem

theorem fuel_sealed (w : World) (p n : Nat) :
    (sealedWorld w p n).fuel = w.fuel := by
  have same (u : World) : (u.store (p+36+n) 11).fuel = u.fuel := rfl
  rw [sealedWorld,same,(layout ..).2.2]

theorem finish_ok {xs r i d p} {w : World} {ys} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length ≤ 3*xs.size) (zero : w.fuel = 0) :
    Returns (live 31 r w) (frame ys) := by
  obtain ⟨u,e⟩ := header (w := w) k z pos room
  have h : xs.size ≤ 4096 := z.small
  exact completed (ys := ys) (p := ptr xs) (w := sealedWorld w (ptr xs) ys.length)
    e ((fuel_sealed ..).trans zero) (by unfold ptr base;omega) (seal_content z room)

theorem stop {xs r i d p} {w : World} {ys} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (pos : p = payload xs + ys.length)
    (room : ys.length ≤ 3*xs.size) (small : d ≤ 4096) (zero : w.fuel = 0) :
    Returns (live 3 r w) (if d = 1 then frame ys else bad) := by
  have br : (if (if word d = 1 then (1 : Word) else 0) = 0 then 32 else 31) =
      (if d = 1 then 31 else 32) := equal (by omega : d ≤ 65536) (by decide : 1 ≤ 65536) _ _
  have step : ∃ u, unitStep (live 3 r w) true writer3 =
      live (if d = 1 then 31 else 32) u w ∧ Keys xs u i d p := by
    air_step [writer3,k.depth,br]
    exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩
  obtain ⟨u,e,l⟩ := step
  by_cases one : d = 1
  · rw [if_pos one] at e ⊢
    exact Returns.before (.single e) (finish_ok l z pos room zero)
  rw [if_neg one] at e ⊢
  exact Returns.before (.single e) (error z l zero rfl)

end ExpressionCompiler
