import BufferCore.Sorting

namespace BufferCore
namespace Counting
open Transform

def out (xs : Array UInt8) := ptr xs + 1024
def slot (xs : Array UInt8) (j : Nat) := ptr xs + j*4

structure Space (xs : Array UInt8) (n : Nat) (h : Heap) : Prop where
  left : h.floor = ptr xs
  right : h.top = out xs + n
  source : ∀ i, i < xs.size → h.cells (base+i) = xs[i]?

theorem Space.read {xs n h} (ok : Space xs n h) {j : Nat} (hj : j < xs.size) :
    h.read (base+j) = some xs[j] := by
  have e := ok.right
  unfold out ptr at e
  rw [Heap.read,if_pos (by omega),ok.source j hj,Array.getElem?_eq_getElem hj]

theorem Space.write {xs n h} (ok : Space xs n h) {a : Nat} (ha : ptr xs ≤ a) (ht : a < out xs+n) :
    h.writable a := by
  rw [Heap.writable,ok.left,ok.right]
  exact ⟨ha,ht⟩

theorem Space.keep {xs n h} (ok : Space xs n h) {a : Nat} (ha : ptr xs ≤ a) (v : UInt8) :
    Space xs n (h.write a v) := by
  refine ⟨ok.left,ok.right,fun j hj => ?_⟩
  rw [write_frame (by unfold ptr at ha; omega),ok.source j hj]

def digit (c k : Nat) : UInt8 := UInt8.ofNat ((c / 256^k) % 256)

def Bins (xs : Array UInt8) (i : Nat) (h : Heap) : Prop :=
  ∀ j < 256, ∀ k < 4, h.cells (slot xs j+k) = some (digit (freq xs i j) k)

theorem cell {xs n h i j k} (space : Space xs n h) (bins : Bins xs i h)
    (hj : j < 256) (hk : k < 4) :
    h.read (slot xs j+k) = some (digit (freq xs i j) k) := by
  have top := space.right
  rw [Heap.read,if_pos (by unfold out ptr at top; unfold slot ptr; omega)]
  exact bins j hj k hk

theorem store_bin {xs n h j k} (space : Space xs n h) (hj : j < 256) (hk : k < 4) :
    h.writable (slot xs j+k) :=
  space.write (by unfold slot; omega) (by unfold slot out; omega)

theorem first (c : Nat) : (digit c 0).toNat = c % 256 := by
  rw [digit,UInt8.toNat_ofNat']
  simp

theorem second {c : Nat} (hc : c ≤ 4096) : (digit c 1).toNat = c / 256 := by
  rw [digit,UInt8.toNat_ofNat']
  simp
  omega

theorem third {c : Nat} (hc : c ≤ 4096) : (digit c 2).toNat = 0 := by
  rw [digit,UInt8.toNat_ofNat']
  omega

theorem fourth {c : Nat} (hc : c ≤ 4096) : (digit c 3).toNat = 0 := by
  rw [digit,UInt8.toNat_ofNat']
  omega

def change (h : Heap) (a c : Nat) : Heap :=
  if c % 256 < 255 then h.write a (UInt8.ofNat (c%256+1))
  else (h.write a 0).write (a+1) (UInt8.ofNat (c/256+1))

theorem change_hit {c k : Nat} {h : Heap} {a : Nat} (hc : c < 4096) (hk : k < 4)
    (old : h.cells (a+k) = some (digit c k)) :
    (change h a c).cells (a+k) = some (digit (c+1) k) := by
  have hv : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp [change,Heap.write] <;> split <;>
    simp [old,← UInt8.toNat_inj,first,second (c := c) (by omega),
      second (c := c+1) (by omega),third (c := c) (by omega),third (c := c+1) (by omega),
      fourth (c := c) (by omega),fourth (c := c+1) (by omega),UInt8.toNat_ofNat'] <;> omega

theorem change_bins {xs : Array UInt8} {i h} (hi : i < xs.size) (hx : xs.size ≤ 4096)
    (bins : Bins xs i h) :
    let v := xs[i].toNat
    Bins xs (i+1) (change h (slot xs v) (freq xs i v)) := by
  intro v j hj k hk
  rw [next hi hj]
  by_cases eq : v = j
  · subst j
    rw [if_pos (show xs[i].toNat = v from rfl)]
    exact change_hit (by have := bounded xs i v; omega) hk (bins v hj k hk)
  · rw [if_neg eq,Nat.add_zero]
    have diff : slot xs j+k ≠ slot xs v := by unfold slot; omega
    have diff' : slot xs j+k ≠ slot xs v+1 := by unfold slot; omega
    unfold change
    split
    · rw [write_frame diff,bins j hj k hk]
    · rw [write_frame diff',write_frame diff,bins j hj k hk]

end Counting
end BufferCore
