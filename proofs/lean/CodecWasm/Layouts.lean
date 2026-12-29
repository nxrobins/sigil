import CodecWasm.Graph

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def operations (p : Fn) (i : Nat) : List Ins :=
  ((p.blocks[i]?.map Block.ops).getD []).flatMap emit

def peel : Nat → Code → Code
  | 0,c => c
  | n+1,.op _ k => peel n k
  | _,_ => .stop

def hint (p : Fn) (i : Nat) (c : PC) (skip : Nat) : Hint :=
  ⟨⟨peel (operations p i).length c.code,c.labels⟩,skip⟩

-- Build finite proof hints from a spanning tree. The checker independently
-- checks every successor including all joins and backward branches.
def edge (h : Hint) (yes : Bool := true) : PC :=
  let ls := h.tail.labels
  match h.tail.code with
  | .op (.get _) (.cond a b k) => ⟨if yes then a else b,⟨k,k⟩::ls⟩
  | .op (.get _) (.op .eqz (.op (.brIf d) k)) =>
    if yes then ⟨k,ls⟩ else (jump d ls).getD ⟨.stop,[]⟩
  | _ => (advance h.skip h.tail).getD ⟨.stop,[]⟩

def cert0 : Layout :=
  let h := hint (entry .encode).meter
  let z0 := h 0 ⟨(candidate .encode).main.code,[]⟩ 0
  let z1 := h 1 (edge z0 true) 1
  let z3 := h 3 (edge z1 true) 2
  let z4 := h 4 (edge z3 true) 0
  let z5 := h 5 (edge z4 true) 2
  let z6 := h 6 (edge z4 false) 0
  let z7 := h 7 (edge z6 true) 1
  let z9 := h 9 (edge z7 true) 0
  let z8 := h 8 (edge z6 false) 0
  let z10 := h 10 (edge z8 true) 2
  let z11 := h 11 (edge z8 false) 2
  let z2 := h 2 (edge z0 false) 1
  [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11]

def cert1 : Layout :=
  let h := hint (entry .streamEncode).meter
  let z0 := h 0 ⟨(candidate .streamEncode).main.code,[]⟩ 2
  let z1 := h 1 (edge z0 true) 0
  let z2 := h 2 (edge z1 true) 0
  let z4 := h 4 (edge z2 true) 1
  let z6 := h 6 (edge z4 true) 2
  let z5 := h 5 (edge z2 false) 1
  let z3 := h 3 (edge z1 false) 0
  let z7 := h 7 (edge z3 true) 0
  let z10 := h 10 (edge z7 true) 2
  let z9 := h 9 (edge z10 true) 0
  let z11 := h 11 (edge z7 false) 2
  let z8 := h 8 (edge z3 false) 1
  [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11]

def cert2 : Layout :=
  let h := hint (entry .decode).meter
  let z0 := h 0 ⟨(candidate .decode).main.code,[]⟩ 0
  let z1 := h 1 (edge z0 true) 1
  let z3 := h 3 (edge z1 true) 2
  let z4 := h 4 (edge z3 true) 0
  let z5 := h 5 (edge z4 true) 0
  let z7 := h 7 (edge z5 true) 0
  let z8 := h 8 (edge z5 false) 1
  let z9 := h 9 (edge z8 true) 0
  let z10 := h 10 (edge z9 true) 0
  let z11 := h 11 (edge z9 false) 1
  let z12 := h 12 (edge z11 true) 0
  let z13 := h 13 (edge z12 true) 0
  let z16 := h 16 (edge z13 true) 2
  let z15 := h 15 (edge z16 true) 0
  let z25 := h 25 (edge z15 true) 0
  let z28 := h 28 (edge z25 true) 0
  let z29 := h 29 (edge z25 false) 2
  let z27 := h 27 (edge z29 true) 0
  let z30 := h 30 (edge z27 true) 0
  let z33 := h 33 (edge z30 true) 2
  let z32 := h 32 (edge z33 true) 0
  let z39 := h 39 (edge z32 true) 1
  let z41 := h 41 (edge z39 true) 0
  let z42 := h 42 (edge z41 true) 1
  let z44 := h 44 (edge z42 true) 2
  let z43 := h 43 (edge z41 false) 1
  let z40 := h 40 (edge z32 false) 1
  let z34 := h 34 (edge z30 false) 0
  let z31 := h 31 (edge z27 false) 0
  let z35 := h 35 (edge z31 true) 0
  let z37 := h 37 (edge z35 true) 3
  let z38 := h 38 (edge z35 false) 0
  let z36 := h 36 (edge z31 false) 2
  let z26 := h 26 (edge z15 false) 1
  let z17 := h 17 (edge z13 false) 0
  let z14 := h 14 (edge z12 false) 0
  let z18 := h 18 (edge z14 true) 0
  let z19 := h 19 (edge z14 false) 1
  let z20 := h 20 (edge z19 true) 0
  let z21 := h 21 (edge z20 true) 2
  let z22 := h 22 (edge z20 false) 0
  let z23 := h 23 (edge z22 true) 0
  let z24 := h 24 (edge z22 false) 3
  let z6 := h 6 (edge z4 false) 0
  let z2 := h 2 (edge z0 false) 0
  [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,
   z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,
   z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,
   z36,z37,z38,z39,z40,z41,z42,z43,z44]

def cert3 : Layout :=
  let h := hint (entry .streamDecode).meter
  let z0 := h 0 ⟨(candidate .streamDecode).main.code,[]⟩ 2
  let z1 := h 1 (edge z0 true) 0
  let z2 := h 2 (edge z1 true) 0
  let z4 := h 4 (edge z2 true) 0
  let z7 := h 7 (edge z4 true) 0
  let z8 := h 8 (edge z4 false) 1
  let z9 := h 9 (edge z8 true) 0
  let z10 := h 10 (edge z9 true) 2
  let z6 := h 6 (edge z10 true) 2
  let z11 := h 11 (edge z9 false) 0
  let z12 := h 12 (edge z11 true) 3
  let z13 := h 13 (edge z11 false) 0
  let z14 := h 14 (edge z13 true) 4
  let z15 := h 15 (edge z13 false) 0
  let z5 := h 5 (edge z2 false) 0
  let z16 := h 16 (edge z5 true) 0
  let z17 := h 17 (edge z5 false) 1
  let z18 := h 18 (edge z17 true) 0
  let z19 := h 19 (edge z18 true) 0
  let z20 := h 20 (edge z18 false) 1
  let z21 := h 21 (edge z20 true) 0
  let z22 := h 22 (edge z21 true) 0
  let z23 := h 23 (edge z21 false) 1
  let z24 := h 24 (edge z23 true) 0
  let z25 := h 25 (edge z24 true) 2
  let z26 := h 26 (edge z24 false) 2
  let z3 := h 3 (edge z1 false) 0
  let z27 := h 27 (edge z3 true) 0
  let z28 := h 28 (edge z3 false) 1
  let z29 := h 29 (edge z28 true) 0
  [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,
   z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,
   z24,z25,z26,z27,z28,z29]

def layout : Tool → Layout
  | .encode => cert0
  | .streamEncode => cert1
  | .decode => cert2
  | .streamDecode => cert3

def limit : Tool → Nat
  | .encode => 771
  | .streamEncode => 196
  | .decode => 360
  | .streamDecode => 157

set_option maxHeartbeats 40000000 in
theorem checked (t : Tool) :
    verify (entry t).meter (layout t) (limit t) (candidate t).main = true := by
  cases t <;> decide +kernel

end CodecWasm
