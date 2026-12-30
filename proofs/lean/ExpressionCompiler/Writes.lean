import ExpressionCompiler.Bits

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def stores (w : World) (p : Nat) : Bytes → World
  | [] => w
  | x::xs => stores (w.store p (UInt8.ofBitVec x)) (p+1) xs

theorem stores_append (w : World) (p : Nat) (a c : Bytes) :
    stores w p (a++c) = stores (stores w p a) (p+a.length) c := by
  induction a generalizing w p with
  | nil => simp [stores]
  | cons x xs ih =>
    rw [List.cons_append,stores,ih,stores,List.length_cons,show p+1+xs.length=p+(xs.length+1) by omega]

theorem layout (w : World) (p : Nat) (a : Bytes) :
    (stores w p a).heap.floor = w.heap.floor ∧ (stores w p a).heap.top = w.heap.top ∧
      (stores w p a).fuel = w.fuel := by
  induction a generalizing w p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih => rw [stores]; exact ih ..

theorem Buffer.push {xs ys p} {w : World} (z : Buffer xs w.heap ys) (vs : Bytes)
    (pos : p = payload xs + ys.length) (room : ys.length+vs.length ≤ 3*xs.size+1) :
    Buffer xs (stores w p vs).heap (ys++vs) := by
  induction vs generalizing w p ys with
  | nil => simpa [stores] using z
  | cons x vs ih =>
    rw [List.length_cons] at room
    rw [stores,←List.singleton_append,←List.append_assoc]
    refine ih (ys := ys++[x]) ?_ (by simp [pos,Nat.add_assoc]) (by simp;omega)
    subst p
    exact z.more (by omega) x

theorem preserves {w : World} {p q : Nat} {a : Bytes} (h : region w.heap q a)
    (b : Bytes) (sep : q+a.length ≤ p ∨ p+b.length ≤ q) :
    region (stores w p b).heap q a := by
  induction b generalizing w p with
  | nil => exact h
  | cons v vs ih =>
    rw [List.length_cons] at sep
    rw [stores]
    exact ih (region_preserve h (by omega)) (by omega)

theorem contains {w : World} {p : Nat} {b : Bytes}
    (lo : base ≤ p) (hi : p+b.length ≤ w.heap.top) : region (stores w p b).heap p b := by
  induction b generalizing w p with
  | nil => simp [region]
  | cons v vs ih =>
    rw [List.length_cons] at hi
    rw [stores]
    apply region_append (a := [v]) (b := vs)
    · apply preserves (a := [v]) _ _ (.inl (by simp))
      exact region_write lo (by omega)
    exact ih (by omega) (by change p+1+vs.length ≤ w.heap.top;omega)

theorem Buffer.addr {xs h ys} (z : Buffer xs h ys) {p}
    (pos : p = payload xs + ys.length) (room : ys.length ≤ 3 * xs.size) :
    (word p).toNat = p ∧ h.writable p := by
  subst p
  have small : xs.size ≤ 4096 := z.small
  exact ⟨value (by unfold payload ptr base;omega),z.space room⟩

end ExpressionCompiler
