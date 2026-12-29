import Expressions.Instances

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def payload (xs : Array UInt8) := ptr xs + 36

def region (h : Heap) (p : Nat) (ys : Bytes) :=
  ∀ i y, ys[i]? = some y → h.read (p+i) = some (UInt8.ofBitVec y)

theorem region_append {h p a b} (l : region h p a) (r : region h (p+a.length) b) :
    region h p (a++b) := by
  intro i y get
  by_cases lt : i < a.length
  · rw [List.getElem?_append_left lt] at get
    exact l _ _ get
  rw [List.getElem?_append_right (by omega)] at get
  rw [show p+i = p+a.length+(i-a.length) by omega]
  exact r _ _ get

theorem region_preserve {h : Heap} {p a y q} (l : region h p a)
    (ne : q < p ∨ p + a.length ≤ q) : region (h.write q y) p a := by
  intro i v get
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have eq : p+i ≠ q := by omega
  simpa only [Heap.read,Heap.write,if_neg eq] using l i v get

theorem region_write {h : Heap} {p y} (lo : base ≤ p) (hi : p < h.top) :
    region (h.write p (UInt8.ofBitVec y)) p [y] := by
  intro i v get
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have zero : i = 0 := by simpa using lt
  subst i
  simp only [List.getElem?_cons_zero,Option.some.injEq] at get
  subst v
  simp [Heap.read,Heap.write,lo,hi]

theorem region_collect {h p a} (l : region h p a) (n : Nat) (hi : n ≤ a.length) :
    (List.range n).mapM (fun j => (h.read (p+j)).map UInt8.toBitVec) =
      some (a.take n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a[n]? = some a[n] := List.getElem?_eq_getElem (by omega)
    rw [List.range_succ,List.mapM_append,ih (by omega),List.take_succ_eq_append_getElem (by omega)]
    simp [l n _ e]

structure Buffer (xs : Array UInt8) (h : Heap) (out : Bytes) : Prop where
  small : xs.size ≤ bound
  floor : h.floor = ptr xs
  top : h.top = ptr xs + (xs.size * 3 + 37)
  input : region h base (bytes xs)
  tag : region h (ptr xs) bad
  data : region h (payload xs) out

theorem setup {xs : Array UInt8} (small : xs.size ≤ bound) (b) :
    Buffer xs (placed .compiler xs b).heap [] := by
  refine ⟨small,rfl,rfl,?_,?_,by simp [region]⟩
  · apply region_preserve (h := initialHeap .compiler xs) (q := ptr xs) _ (.inr (by simp [bytes,ptr]))
    intro i y get
    simp only [bytes,List.getElem?_map,Array.getElem?_toList] at get
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp get
    have := (Array.getElem?_eq_some_iff.mp e).choose
    simp [Heap.read,initialHeap,Heap.start,amount,ptr,e,show base+i < base+xs.size+(xs.size*3+37) by omega]
  exact region_write (h := initialHeap .compiler xs) (Nat.le_add_right _ _) (output_slot ..).2

theorem Buffer.space {xs h ys} (z : Buffer xs h ys) (room : ys.length ≤ 3 * xs.size) :
    h.writable (payload xs + ys.length) := by
  unfold Heap.writable
  rw [z.floor,z.top,payload]
  omega

theorem Buffer.more {xs h ys} (z : Buffer xs h ys) (room : ys.length ≤ 3 * xs.size)
    (y : Byte) :
    Buffer xs (h.write (payload xs + ys.length) (UInt8.ofBitVec y)) (ys ++ [y]) := by
  have hi := (z.space room).2
  refine ⟨z.small,z.floor,z.top,region_preserve z.input (.inr ?_),
    region_preserve z.tag (.inr ?_),region_append (region_preserve z.data (.inr (Nat.le_refl _)))
      (region_write ?_ hi)⟩
  · simp [payload,ptr,bytes]; omega
  · simp [payload,bad]; omega
  · unfold payload ptr; omega

end ExpressionCompiler
