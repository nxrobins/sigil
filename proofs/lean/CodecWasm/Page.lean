import CodecWasm.Representation

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)

theorem load_page {w : Codec.Air.Store} {a : Nat} {v : Byte}
    (low : a ≥ 1024) (get : w.input[a-1024]? = some v) :
    (memory w).page a = v ∧
    (memory w).read a = memory {w with log := .read a v::w.log} := by
  have hi := (Array.getElem?_eq_some_iff.mp get).choose
  have eq : (memory w).page a = v := by
    simp [memory,page,show ¬a < 1024 by omega,
      show a < w.base by unfold Codec.Air.Store.base; omega,get]
  exact ⟨eq,by rw [Store.read,eq]; rfl⟩

theorem cell_empty (n i : Nat) : cell (some (Array.replicate n none)) i = 0 := by
  simp [cell,Array.getElem?_replicate]
  split <;> rfl

theorem alloc_page {w : Codec.Air.Store} (empty : w.output = none) (n : Nat) :
    (memory w).alloc n = memory {w with output := some (Array.replicate n none), log := .alloc w.base n :: w.log} := by
  simp [memory,Store.alloc,empty,Codec.Air.Store.base]
  funext i
  simp [page,Codec.Air.Store.base,empty,cell_empty]
  split <;> rfl

theorem cell_update (ys : Array (Option Byte)) (d i : Nat) (v : Byte) (h : d < ys.size) :
    cell (some (ys.setIfInBounds d (some v))) i = if i = d then v else cell (some ys) i := by
  rw [Array.setIfInBounds, dif_pos h]
  by_cases eq : i = d
  · subst i; simp [cell,h]
  simp [cell,eq,Ne.symm eq]

theorem store_page {w : Codec.Air.Store} {a : Nat} {ys : Array (Option Byte)}
    (buf : w.output = some ys) (lo : w.base ≤ a) (hi : a-w.base < ys.size) (v : Byte) :
    (memory w).write a v = memory {w with output := some (ys.setIfInBounds (a-w.base) (some v)), log := .write a v :: w.log} := by
  simp [memory,Store.write,buf,Codec.Air.Store.base]
  funext i
  simp only [page,Codec.Air.Store.base,buf] at *
  rw [cell_update _ _ _ _ hi]
  repeat' first | rfl | omega | split

end CodecWasm
