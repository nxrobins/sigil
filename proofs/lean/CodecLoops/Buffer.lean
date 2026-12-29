import Codec.Evidence

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- The uninitialized suffix is deliberately distinct from a run of zero bytes.
def filled (ys : Bytes) (cap : Nat) :=
  (ys.map some ++ List.replicate (cap-ys.length) none).toArray

theorem empty (n : Nat) :
    Array.replicate n (none : Option Byte) = filled [] n := by simp [filled]

theorem size {ys : Bytes} {cap : Nat} (h : ys.length ≤ cap) :
    (filled ys cap).size = cap := by simp [filled]; omega

theorem push {ys : Bytes} {cap i : Nat} (v : Byte)
    (off : i = ys.length) (room : i < cap) :
    (filled ys cap).setIfInBounds i (some v) = filled (ys ++ [v]) cap := by
  subst i
  apply Array.toList_inj.mp
  simp only [filled,Array.toList_setIfInBounds,List.toList_toArray,List.map_append,
    List.length_append,List.length_singleton]
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self,
    show cap - ys.length = (cap-(ys.length+1))+1 by omega,List.replicate_succ]
  simp

theorem unpack (ys : Bytes) : (ys.map some).mapM (m := Option) id = some ys := by
  induction ys with
  | nil => rfl
  | cons v ys ih => simp [List.mapM_cons,ih]

def packed (xs : Array Byte) (n : Nat) := (1024 + xs.size)*4294967296 + n

theorem exposes {xs : Array Byte} {ys : Bytes} {cap : Nat} (r : Regs) (b : Nat)
    (log : List Event) (fit : ys.length ≤ cap) (page : 1024+xs.size+cap ≤ 65536) :
    readResult ⟨.done (packed xs ys.length), r, ⟨xs,some (filled ys cap),b,log⟩⟩ = some ys := by
  have hn : ys.length < 2^32 := by omega
  have hi : packed xs ys.length / 2^32 = 1024 + xs.size := by
    unfold packed
    rw [Nat.mul_comm,show (4294967296 : Nat) = 2^32 by rfl,Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hn,Nat.add_zero]
  have low : packed xs ys.length % 2^32 = ys.length := by
    unfold packed
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hn]
  have top : packed xs ys.length < 2^63 := by unfold packed; omega
  simp only [readResult,Store.base,hi,low,top,size fit,fit,Option.bind_some,guard,true_and,
    bind,pure,if_true]
  have take : (filled ys cap).toList.take ys.length = ys.map some := by
    simp only [filled,List.toList_toArray]
    simpa only [List.length_map] using List.take_left (l₁ := ys.map some) (l₂ := List.replicate (cap-ys.length) none)
  rw [take,unpack]

theorem get {xs : Array Byte} {i : Nat} {x : Byte} {rest : Bytes}
    (h : xs.toList.drop i = x :: rest) : xs[i]? = some x := by
  have eq : (xs.toList.drop i)[0]? = some x := by rw [h]; rfl
  rwa [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList] at eq

theorem next {xs : Array Byte} {i : Nat} {x : Byte} {rest : Bytes}
    (h : xs.toList.drop i = x :: rest) : xs.toList.drop (i+1) = rest := by
  rw [← List.drop_drop,h]; rfl

end Codec.Loops
