import CodecDecode.Base

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def setup (call : Target) (s : State) (dst : Nat) :=
  ([.lit 13 4294967296, .bin .mul 12 dst 13, .lit 14 1, .bin .add 11 12 14] : List Op).foldl
    (perform call true) s

theorem setup_aux (call : Target) (xs : Array Byte) (cap b : Nat) (r : Regs) (dst m v : Nat)
    (e : evaluate (put r 13 4294967296) (.bin .mul 12 dst 13) =
      some (put (put r 13 4294967296) 12 m))
    (f : let a := put (put (put r 13 4294967296) 12 m) 14 1
         evaluate a (.bin .add 11 12 14) = some (put a 11 v)) :
    let a := put (put (put r 13 4294967296) 12 m) 14 1
    setup call (active 0 r xs [1] cap b (initLog xs cap)) dst =
      active 0 (put a 11 v) xs [1] cap b (initLog xs cap) := by
  dsimp only at f
  have lit : evaluate r (.lit 13 4294967296) = some (put r 13 4294967296) := rfl
  have one (u : Regs) : evaluate u (.lit 14 1) = some (put u 14 1) := rfl
  simp only [setup,List.foldl_cons,List.foldl_nil,perform,act,active,lit,e,one,f]

theorem setup_eq (call : Target) (xs : Array Byte) (cap b : Nat) (r : Regs) (dst : Nat)
    (h : r dst = some (delta xs)) (d : dst ≠ 13) (hx : xs.size ≤ 5464) :
    let a := put (put (put r 13 4294967296) 12 (delta xs * 4294967296)) 14 1
    setup call (active 0 r xs [1] cap b (initLog xs cap)) dst =
      active 0 (put a 11 (packed xs 1)) xs [1] cap b (initLog xs cap) := by
  have mul := pack_ok (p := delta xs) (by unfold delta; omega)
  have add := add_ok (p := delta xs) (n := 1) (by unfold delta; omega) (by decide)
  have e := binary 12 dst 13 (r := put r 13 4294967296) (by simp [lookup,d,h]) rfl mul
  let a := put (put (put r 13 4294967296) 12 (delta xs * 4294967296)) 14 1
  have f : evaluate a (.bin .add 11 12 14) = some (put a 11 (packed xs 1)) :=
    binary 11 12 14 rfl rfl add
  exact setup_aux call xs cap b r dst _ _ e f

def prepS (xs : Array Byte) (b : Nat) :=
  ([.lit 6 3, .bin .mul 5 1 6, .lit 7 4, .bin .div 4 5 7,
    .lit 8 1, .bin .add 3 4 8, .alloc 2 3, .lit 10 1, .store 2 10] : List Op).foldl
    (perform (spec .streamDecode) true) (begin xs b)

theorem preS (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 5464) :
    let cap := xs.size*3/4+1
    ∃ r, setup (spec .streamDecode) (prepS xs b) 2 =
      active 0 r xs [1] cap b (initLog xs cap) ∧
      r 0 = some 1024 ∧ r 1 = some xs.size ∧ r 2 = some (delta xs) ∧
      r 11 = some (packed xs 1) := by
  let cap := xs.size*3/4+1
  have part : ∃ r, prepS xs b = active 0 r xs [1] cap b (initLog xs cap) ∧
      r 0 = some 1024 ∧ r 1 = some xs.size ∧ r 2 = some (delta xs) := by
    dw [prepS,initLog,cap]
  obtain ⟨r,eq,h0,h1,hd⟩ := part
  rw [eq,setup_eq _ xs cap b r 2 hd (by decide) hx]
  refine ⟨_,rfl,?_⟩
  simp [lookup,h0,h1,hd]

theorem startS (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 5464) :
    let cap := xs.size*3/4+1
    ∃ r, advance .streamDecode 1 (begin xs b) =
      active 1 r xs [1] cap b (initLog xs cap) ∧ SK r xs 0 0 0 1 := by
  obtain ⟨r,eq,h0,h1,hd,he⟩ := preS xs b hx
  have e : advance .streamDecode 1 (begin xs b) =
      finish (([.lit 15 0,.lit 16 1,.lit 17 0,.lit 18 1] : List Op).foldl
      (perform (spec .streamDecode) true) (setup (spec .streamDecode) (prepS xs b) 2)) (.jump 1) := rfl
  rw [e,eq]
  dw []
  constructor <;> simp [lookup,h0,h1,hd,he]


end Codec.Decoders
