import BufferCore.Code

namespace BufferCore

def slots (count : Nat) (flags units : List Nat) : List Ty :=
  (List.range count).map fun i => if flags.contains i then .flag else
    if units.contains i then .unit else .num

def reverse : Program :=
  ⟨slots 16 [4] [10],
  [⟨[.alloc 2 1,.lit 3 0], .jump 1⟩,
   ⟨[.bin .lt 4 3 1], .loop 4 2 3⟩,
   ⟨[.bin .add 7 0 1,.lit 8 1,.bin .sub 6 7 8,.bin .sub 5 6 3,.load 9 5,
     .bin .add 11 2 3,.store 11 9,.lit 12 1,.bin .add 3 3 12], .jump 1⟩,
   ⟨[.lit 15 4294967296,.bin .mul 14 2 15,.bin .add 13 14 1], .ret 13⟩]⟩

theorem reverse_wf : reverse.wf = true := by decide +kernel

def upper : Program :=
  ⟨slots 23 [4,7,9] [11,15,17],
  [⟨[.alloc 2 1,.lit 3 0], .jump 1⟩,
   ⟨[.bin .lt 4 3 1], .loop 4 2 3⟩,
   ⟨[.bin .add 6 0 3,.load 5 6,.lit 8 97,.bin .ge 7 5 8], .branch 7 4 5 7⟩,
   ⟨[.lit 22 4294967296,.bin .mul 21 2 22,.bin .add 20 21 1], .ret 20⟩,
   ⟨[.lit 10 122,.bin .le 9 5 10], .branch 9 7 8 7⟩,
   ⟨[.bin .add 18 2 3,.store 18 5], .jump 6⟩,
   ⟨[.lit 19 1,.bin .add 3 3 19], .jump 1⟩,
   ⟨[.bin .add 12 2 3,.lit 14 32,.bin .sub 13 5 14,.store 12 13], .jump 6⟩,
   ⟨[.bin .add 16 2 3,.store 16 5], .jump 6⟩]⟩

theorem upper_wf : upper.wf = true := by decide +kernel

def sort : Program :=
  ⟨slots 100 [5,12,19,29,43,66,91] [7,21,24,31,36,45,50,57,92],
  [⟨[.lit 3 1024,.alloc 2 3,.lit 4 0], .jump 1⟩,
   ⟨[.lit 6 1024,.bin .lt 5 4 6], .loop 5 2 3⟩,
   ⟨[.bin .add 8 2 4,.lit 9 0,.store 8 9,.lit 10 1,.bin .add 4 4 10], .jump 1⟩,
   ⟨[.lit 11 0], .jump 4⟩,
   ⟨[.bin .lt 12 11 1], .loop 12 5 6⟩,
   ⟨[.bin .add 14 0 11,.load 13 14,.lit 17 4,.bin .mul 16 13 17,
     .bin .add 15 2 16,.load 18 15,.lit 20 255,.bin .lt 19 18 20], .branch 19 7 8 10⟩,
   ⟨[.alloc 63 1,.lit 64 0,.lit 65 0], .jump 14⟩,
   ⟨[.lit 23 1,.bin .add 22 18 23,.store 15 22], .jump 9⟩,
   ⟨[.lit 25 0,.store 15 25,.lit 28 1,.bin .add 27 15 28,.load 26 27,
     .lit 30 255,.bin .lt 29 26 30], .branch 29 10 11 10⟩,
   ⟨[.lit 62 1,.bin .add 11 11 62], .jump 4⟩,
   ⟨[.lit 33 1,.bin .add 32 15 33,.lit 35 1,.bin .add 34 26 35,.store 32 34], .jump 9⟩,
   ⟨[.lit 38 1,.bin .add 37 15 38,.lit 39 0,.store 37 39,.lit 42 2,
     .bin .add 41 15 42,.load 40 41,.lit 44 255,.bin .lt 43 40 44], .branch 43 12 13 10⟩,
   ⟨[.lit 47 2,.bin .add 46 15 47,.lit 49 1,.bin .add 48 40 49,.store 46 48], .jump 9⟩,
   ⟨[.lit 52 2,.bin .add 51 15 52,.lit 53 0,.store 51 53,.lit 56 3,
     .bin .add 55 15 56,.load 54 55,.lit 59 3,.bin .add 58 15 59,.lit 61 1,
     .bin .add 60 54 61,.store 58 60], .jump 9⟩,
   ⟨[.lit 67 256,.bin .lt 66 65 67], .loop 66 15 16⟩,
   ⟨[.lit 70 4,.bin .mul 69 65 70,.bin .add 68 2 69,.load 71 68,.lit 74 1,
     .bin .add 73 68 74,.load 72 73,.lit 77 2,.bin .add 76 68 77,.load 75 76,
     .lit 80 3,.bin .add 79 68 80,.load 78 79,.lit 85 256,.bin .mul 84 72 85,
     .bin .add 83 71 84,.lit 87 65536,.bin .mul 86 75 87,.bin .add 82 83 86,
     .lit 89 16777216,.bin .mul 88 78 89,.bin .add 81 82 88,.lit 90 0], .jump 17⟩,
   ⟨[.lit 99 4294967296,.bin .mul 98 63 99,.bin .add 97 98 1], .ret 97⟩,
   ⟨[.bin .lt 91 90 81], .loop 91 18 19⟩,
   ⟨[.bin .add 93 63 64,.store 93 65,.lit 94 1,.bin .add 64 64 94,.lit 95 1,
     .bin .add 90 90 95], .jump 17⟩,
   ⟨[.lit 96 1,.bin .add 65 65 96], .jump 14⟩]⟩

theorem sort_wf : sort.wf = true := by decide +kernel

end BufferCore
