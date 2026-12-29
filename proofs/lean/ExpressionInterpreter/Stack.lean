import ExpressionInterpreter.Arithmetic

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def bottom (xs : Array UInt8) := ptr xs + 21

-- The head of the logical stack occupies the last eight live bytes.
def imageOf : List Word → Bytes
  | [] => []
  | x::s => imageOf s ++ little x

def top (xs : Array UInt8) (s : List Word) := bottom xs + (imageOf s).length

theorem footprint (s : List Word) : (imageOf s).length = 8*s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [imageOf,List.length_append,ih,show (little x).length = 8 from rfl,List.length_cons]
    omega

theorem more (xs : Array UInt8) (x : Word) (s : List Word) : top xs (x::s) = top xs s + 8 := by
  unfold top
  rw [imageOf,List.length_append,show (little x).length = 8 from rfl,Nat.add_assoc]

structure Stack (xs : Array UInt8) (h : Heap) (a : Bytes) : Prop where
  small : xs.size ≤ bound
  floor : h.floor = ptr xs
  limit : h.top = bottom xs + xs.size
  input : region h base (bytes xs)
  errorByte : region h (ptr xs) bad
  data : region h (bottom xs) a

theorem setup {xs : Array UInt8} (small : xs.size ≤ bound) (b) :
    Stack xs (placed .interpreter xs b).heap [] := by
  refine ⟨small,rfl,?_,?_,?_,by simp [region]⟩
  · change ptr xs + (xs.size+21) = ptr xs + 21 + xs.size;omega
  · apply region_preserve (h := initialHeap .interpreter xs) (q := ptr xs) _ (.inr (by simp [bytes,ptr]))
    intro i y get
    simp only [bytes,List.getElem?_map,Array.getElem?_toList] at get
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp get
    have := (Array.getElem?_eq_some_iff.mp e).choose
    simp [Heap.read,initialHeap,Heap.start,amount,ptr,e,show base+i < base+xs.size+(xs.size+21) by omega]
  exact region_write (h := initialHeap .interpreter xs) (Nat.le_add_right _ _) (output_slot ..).2

theorem Stack.page {xs h a} (m : Stack xs h a) : bottom xs + xs.size ≤ 65536 := by
  have n : xs.size ≤ 4096 := m.small
  unfold bottom ptr base; omega

theorem Stack.address {xs h a p} (m : Stack xs h a)
    (pos : p = bottom xs + a.length) (room : a.length < xs.size) :
    (word p).toNat = p ∧ h.writable p := by
  have hi := m.page
  refine ⟨value (by omega),?_⟩
  rw [Heap.writable,m.floor,m.limit,pos,bottom]; omega

theorem Stack.push {xs h a p} (m : Stack xs h a)
    (pos : p = bottom xs + a.length) (room : a.length < xs.size) (x : Byte) :
    Stack xs (h.write p (UInt8.ofBitVec x)) (a ++ [x]) := by
  subst p
  refine ⟨m.small,m.floor,m.limit,region_preserve m.input (.inr ?_),
    region_preserve m.errorByte (.inr ?_),region_append (region_preserve m.data (.inr (Nat.le_refl _)))
      (region_write ?_ (m.address rfl room).2.2)⟩
  · simp [bottom,ptr,bytes];omega
  · simp [bottom,bad];omega
  · unfold bottom ptr;omega

theorem Stack.pop {xs h x s} (m : Stack xs h (imageOf (x::s))) :
    Stack xs h (imageOf s) ∧ region h (top xs s) (little x) := by
  have buf := m.data
  rw [imageOf] at buf
  refine ⟨⟨m.small,m.floor,m.limit,m.input,m.errorByte,?_⟩,?_⟩
  · intro j y e
    have small := (List.getElem?_eq_some_iff.mp e).choose
    exact buf _ _ (by rw [List.getElem?_append_left small];exact e)
  intro j y e
  rw [top,Nat.add_assoc]
  exact buf _ _ (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact e)

end ExpressionInterpreter
