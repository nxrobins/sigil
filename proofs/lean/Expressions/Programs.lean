import Expressions.Air

namespace Expressions.Air

-- Structured references for the two observed A0 programs. Replay
-- compares all fields with separately captured A0, A1 and A2 literals.
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

inductive Guest where
  | interpreter | compiler
deriving DecidableEq, Repr

def reader0 : Block :=
  ⟨[.base (.lit 4 21), .base (.bin .add 3 1 4), .base (.alloc 2 3),
    .base (.lit 6 1), .base (.store 2 6), .base (.lit 9 4294967296),
    .base (.bin .mul 8 2 9), .base (.lit 10 1), .base (.bin .add 7 8 10),
    .base (.lit 12 21), .base (.bin .add 11 2 12), .base (.copy 13 11),
    .base (.lit 14 0)], .jump 1⟩

def reader1 : Block :=
  ⟨[.base (.bin .lt 15 14 1)], .loop 15 2 3⟩

def reader2 : Block :=
  ⟨[.base (.bin .add 17 0 14), .base (.load 16 17), .base (.lit 18 1),
    .base (.bin .add 14 14 18), .base (.lit 20 0), .extra .eq 19 16 20], .branch 19 4 5 2⟩

def reader3 : Block :=
  ⟨[.base (.lit 79 8), .base (.bin .add 78 11 79), .extra .eq 77 13 78], .branch 77 42 43 0⟩

def reader4 : Block :=
  ⟨[.base (.lit 23 8), .base (.bin .add 22 14 23), .extra .gt 21 22 1], .branch 21 6 7 9⟩

def reader5 : Block :=
  ⟨[.extra .eq 32 13 11], .branch 32 12 13 15⟩

def reader6 : Block :=
  ⟨[], .ret 7⟩

def reader7 : Block :=
  ⟨[], .jump 8⟩

def reader8 : Block :=
  ⟨[.base (.lit 25 8), .base (.bin .add 24 14 25)], .jump 9⟩

def reader9 : Block :=
  ⟨[.base (.bin .lt 26 14 24)], .loop 26 10 11⟩

def reader10 : Block :=
  ⟨[.base (.bin .add 29 0 14), .base (.load 28 29), .base (.store 13 28),
    .base (.lit 30 1), .base (.bin .add 14 14 30), .base (.lit 31 1),
    .base (.bin .add 13 13 31)], .jump 9⟩

def reader11 : Block :=
  ⟨[], .jump 1⟩

def reader12 : Block :=
  ⟨[], .ret 7⟩

def reader13 : Block :=
  ⟨[], .jump 14⟩

def reader14 : Block :=
  ⟨[.base (.lit 33 0), .base (.lit 35 8), .base (.bin .sub 34 13 35)], .jump 15⟩

def reader15 : Block :=
  ⟨[.extra .gt 36 13 34], .loop 36 16 17⟩

def reader16 : Block :=
  ⟨[.base (.lit 37 1), .base (.bin .sub 13 13 37), .base (.lit 39 256),
    .base (.bin .mul 38 33 39), .base (.load 40 13), .base (.bin .add 33 38 40)], .jump 15⟩

def reader17 : Block :=
  ⟨[.base (.lit 41 0), .base (.lit 43 3), .base (.bin .lt 42 16 43)], .branch 42 18 19 21⟩

def reader18 : Block :=
  ⟨[.base (.lit 45 1), .base (.bin .sub 44 45 16), .base (.bin .sub 41 44 33)], .jump 20⟩

def reader19 : Block :=
  ⟨[.extra .eq 46 13 11], .branch 46 21 22 24⟩

def reader20 : Block :=
  ⟨[.base (.lit 70 8), .base (.bin .add 69 13 70)], .jump 39⟩

def reader21 : Block :=
  ⟨[], .ret 7⟩

def reader22 : Block :=
  ⟨[], .jump 23⟩

def reader23 : Block :=
  ⟨[.base (.lit 47 0), .base (.lit 49 8), .base (.bin .sub 48 13 49)], .jump 24⟩

def reader24 : Block :=
  ⟨[.extra .gt 50 13 48], .loop 50 25 26⟩

def reader25 : Block :=
  ⟨[.base (.lit 51 1), .base (.bin .sub 13 13 51), .base (.lit 53 256),
    .base (.bin .mul 52 47 53), .base (.load 54 13), .base (.bin .add 47 52 54)], .jump 24⟩

def reader26 : Block :=
  ⟨[.base (.lit 56 3), .extra .eq 55 16 56], .branch 55 27 28 21⟩

def reader27 : Block :=
  ⟨[.base (.bin .add 41 47 33)], .jump 20⟩

def reader28 : Block :=
  ⟨[.base (.lit 58 4), .extra .eq 57 16 58], .branch 57 29 30 21⟩

def reader29 : Block :=
  ⟨[.base (.bin .sub 41 47 33)], .jump 20⟩

def reader30 : Block :=
  ⟨[.base (.lit 60 5), .extra .eq 59 16 60], .branch 59 31 32 21⟩

def reader31 : Block :=
  ⟨[.base (.bin .mul 41 47 33)], .jump 20⟩

def reader32 : Block :=
  ⟨[.base (.lit 62 6), .extra .eq 61 16 62], .branch 61 33 34 21⟩

def reader33 : Block :=
  ⟨[.extra .band 41 47 33], .jump 20⟩

def reader34 : Block :=
  ⟨[.base (.lit 64 7), .extra .eq 63 16 64], .branch 63 35 36 21⟩

def reader35 : Block :=
  ⟨[.extra .bor 41 47 33], .jump 20⟩

def reader36 : Block :=
  ⟨[.base (.lit 66 8), .extra .eq 65 16 66], .branch 65 37 38 21⟩

def reader37 : Block :=
  ⟨[.extra .bor 67 47 33, .extra .band 68 47 33, .base (.bin .sub 41 67 68)], .jump 20⟩

def reader38 : Block :=
  ⟨[], .ret 7⟩

def reader39 : Block :=
  ⟨[.base (.bin .lt 71 13 69)], .loop 71 40 41⟩

def reader40 : Block :=
  ⟨[.base (.lit 74 255), .extra .band 73 41 74, .base (.store 13 73),
    .base (.lit 75 8), .extra .shr 41 41 75, .base (.lit 76 1),
    .base (.bin .add 13 13 76)], .jump 39⟩

def reader41 : Block :=
  ⟨[], .jump 1⟩

def reader42 : Block :=
  ⟨[.base (.lit 80 0)], .jump 44⟩

def reader43 : Block :=
  ⟨[], .ret 7⟩

def reader44 : Block :=
  ⟨[.extra .gt 81 13 11], .loop 81 45 46⟩

def reader45 : Block :=
  ⟨[.base (.lit 82 1), .base (.bin .sub 13 13 82), .base (.lit 84 256),
    .base (.bin .mul 83 80 84), .base (.load 85 13), .base (.bin .add 80 83 85)], .jump 44⟩

def reader46 : Block :=
  ⟨[.base (.copy 86 80), .base (.lit 88 0), .extra .gt 87 80 88], .branch 87 47 48 50⟩

def reader47 : Block :=
  ⟨[.base (.lit 89 0), .base (.bin .sub 86 89 80)], .jump 49⟩

def reader48 : Block :=
  ⟨[], .jump 49⟩

def reader49 : Block :=
  ⟨[.base (.lit 91 19), .base (.bin .add 90 2 91), .base (.lit 94 1),
    .base (.bin .add 93 90 94), .base (.lit 95 10), .base (.store 93 95),
    .base (.lit 98 48), .base (.lit 100 10), .extra .remS 99 86 100,
    .base (.bin .sub 97 98 99), .base (.store 90 97), .base (.lit 101 10),
    .extra .divS 86 86 101], .jump 50⟩

def reader50 : Block :=
  ⟨[.base (.lit 103 0), .base (.bin .lt 102 86 103)], .loop 102 51 52⟩

def reader51 : Block :=
  ⟨[.base (.lit 104 1), .base (.bin .sub 90 90 104), .base (.lit 107 48),
    .base (.lit 109 10), .extra .remS 108 86 109, .base (.bin .sub 106 107 108),
    .base (.store 90 106), .base (.lit 110 10), .extra .divS 86 86 110], .jump 50⟩

def reader52 : Block :=
  ⟨[.base (.lit 112 0), .base (.bin .lt 111 80 112)], .branch 111 53 54 56⟩

def reader53 : Block :=
  ⟨[.base (.lit 113 1), .base (.bin .sub 90 90 113), .base (.lit 115 45),
    .base (.store 90 115)], .jump 55⟩

def reader54 : Block :=
  ⟨[], .jump 55⟩

def reader55 : Block :=
  ⟨[.base (.lit 118 4294967296), .base (.bin .mul 117 90 118), .base (.bin .sub 119 11 90),
    .base (.bin .add 116 117 119)], .ret 116⟩

def reader : Program :=
  ⟨[.num, .num, .num, .num, .num, .unit, .num, .num, .num, .num, .num, .num, .num, .num,
    .num, .flag, .num, .num, .num, .flag, .num, .flag, .num, .num, .num, .num, .flag, .unit,
    .num, .num, .num, .num, .flag, .num, .num, .num, .flag, .num, .num, .num, .num, .num,
    .flag, .num, .num, .num, .flag, .num, .num, .num, .flag, .num, .num, .num, .num, .flag,
    .num, .flag, .num, .flag, .num, .flag, .num, .flag, .num, .flag, .num, .num, .num, .num,
    .num, .flag, .unit, .num, .num, .num, .num, .flag, .num, .num, .num, .flag, .num, .num,
    .num, .num, .num, .flag, .num, .num, .num, .num, .unit, .num, .num, .num, .unit, .num,
    .num, .num, .num, .num, .flag, .num, .num, .unit, .num, .num, .num, .num, .num, .flag,
    .num, .num, .unit, .num, .num, .num, .num, .num],
   [reader0, reader1, reader2, reader3, reader4, reader5, reader6, reader7, reader8,
    reader9, reader10, reader11, reader12, reader13, reader14, reader15, reader16, reader17,
    reader18, reader19, reader20, reader21, reader22, reader23, reader24, reader25, reader26,
    reader27, reader28, reader29, reader30, reader31, reader32, reader33, reader34, reader35,
    reader36, reader37, reader38, reader39, reader40, reader41, reader42, reader43, reader44,
    reader45, reader46, reader47, reader48, reader49, reader50, reader51, reader52, reader53,
    reader54, reader55]⟩

def writer0 : Block :=
  ⟨[.base (.lit 5 3), .base (.bin .mul 4 1 5), .base (.lit 6 37),
    .base (.bin .add 3 4 6), .base (.alloc 2 3), .base (.lit 8 1),
    .base (.store 2 8), .base (.lit 11 4294967296), .base (.bin .mul 10 2 11),
    .base (.lit 12 1), .base (.bin .add 9 10 12), .base (.lit 13 0),
    .base (.lit 14 0), .base (.lit 16 36), .base (.bin .add 15 2 16)], .jump 1⟩

def writer1 : Block :=
  ⟨[.base (.bin .lt 17 13 1)], .loop 17 2 3⟩

def writer2 : Block :=
  ⟨[.base (.bin .add 19 0 13), .base (.load 18 19), .base (.lit 20 1),
    .base (.bin .add 13 13 20), .base (.lit 22 0), .extra .eq 21 18 22], .branch 21 4 5 2⟩

def writer3 : Block :=
  ⟨[.base (.lit 90 1), .extra .eq 89 14 90], .branch 89 31 32 0⟩

def writer4 : Block :=
  ⟨[.base (.lit 25 8), .base (.bin .add 24 13 25), .extra .gt 23 24 1], .branch 23 6 7 9⟩

def writer5 : Block :=
  ⟨[.base (.lit 55 0), .extra .eq 54 14 55], .branch 54 15 16 18⟩

def writer6 : Block :=
  ⟨[], .ret 9⟩

def writer7 : Block :=
  ⟨[], .jump 8⟩

def writer8 : Block :=
  ⟨[.base (.lit 26 0), .base (.lit 28 8), .base (.bin .add 27 13 28)], .jump 9⟩

def writer9 : Block :=
  ⟨[.extra .gt 29 27 13], .loop 29 10 11⟩

def writer10 : Block :=
  ⟨[.base (.lit 30 1), .base (.bin .sub 27 27 30), .base (.lit 32 256),
    .base (.bin .mul 31 26 32), .base (.bin .add 34 0 27), .base (.load 33 34),
    .base (.bin .add 26 31 33)], .jump 9⟩

def writer11 : Block :=
  ⟨[.base (.lit 35 8), .base (.bin .add 13 13 35), .base (.lit 37 66),
    .base (.store 15 37), .base (.lit 38 1), .base (.bin .add 15 15 38),
    .base (.lit 40 9), .base (.bin .add 39 15 40)], .jump 12⟩

def writer12 : Block :=
  ⟨[.base (.bin .lt 41 15 39)], .loop 41 13 14⟩

def writer13 : Block :=
  ⟨[.base (.lit 44 128), .base (.lit 46 127), .extra .band 45 26 46,
    .base (.bin .add 43 44 45), .base (.store 15 43), .base (.lit 47 7),
    .extra .shr 26 26 47, .base (.lit 48 1), .base (.bin .add 15 15 48)], .jump 12⟩

def writer14 : Block :=
  ⟨[.base (.lit 51 127), .extra .band 50 26 51, .base (.store 15 50),
    .base (.lit 52 1), .base (.bin .add 15 15 52), .base (.lit 53 1),
    .base (.bin .add 14 14 53)], .jump 1⟩

def writer15 : Block :=
  ⟨[], .ret 9⟩

def writer16 : Block :=
  ⟨[], .jump 17⟩

def writer17 : Block :=
  ⟨[.base (.lit 57 3), .base (.bin .lt 56 18 57)], .branch 56 18 19 2⟩

def writer18 : Block :=
  ⟨[.base (.lit 59 66), .base (.store 15 59), .base (.lit 62 1),
    .base (.bin .add 61 15 62), .base (.lit 63 127), .base (.store 61 63),
    .base (.lit 65 1), .extra .eq 64 18 65], .branch 64 20 21 23⟩

def writer19 : Block :=
  ⟨[.base (.lit 76 2), .base (.bin .lt 75 14 76)], .branch 75 23 24 26⟩

def writer20 : Block :=
  ⟨[.base (.lit 68 2), .base (.bin .add 67 15 68), .base (.lit 69 126),
    .base (.store 67 69)], .jump 22⟩

def writer21 : Block :=
  ⟨[.base (.lit 72 2), .base (.bin .add 71 15 72), .base (.lit 73 133),
    .base (.store 71 73)], .jump 22⟩

def writer22 : Block :=
  ⟨[.base (.lit 74 3), .base (.bin .add 15 15 74)], .jump 1⟩

def writer23 : Block :=
  ⟨[], .ret 9⟩

def writer24 : Block :=
  ⟨[], .jump 25⟩

def writer25 : Block :=
  ⟨[.base (.lit 78 6), .base (.bin .lt 77 18 78)], .branch 77 26 27 29⟩

def writer26 : Block :=
  ⟨[.base (.lit 81 121), .base (.bin .add 80 18 81), .base (.store 15 80)], .jump 28⟩

def writer27 : Block :=
  ⟨[.base (.lit 83 8), .extra .gt 82 18 83], .branch 82 29 30 29⟩

def writer28 : Block :=
  ⟨[.base (.lit 87 1), .base (.bin .sub 14 14 87), .base (.lit 88 1),
    .base (.bin .add 15 15 88)], .jump 1⟩

def writer29 : Block :=
  ⟨[], .ret 9⟩

def writer30 : Block :=
  ⟨[.base (.lit 86 125), .base (.bin .add 85 18 86), .base (.store 15 85)], .jump 28⟩

def writer31 : Block :=
  ⟨[.base (.lit 93 0), .base (.bin .add 92 2 93), .base (.lit 94 0),
    .base (.store 92 94), .base (.lit 97 1), .base (.bin .add 96 2 97),
    .base (.lit 98 97), .base (.store 96 98), .base (.lit 101 2),
    .base (.bin .add 100 2 101), .base (.lit 102 115), .base (.store 100 102),
    .base (.lit 105 3), .base (.bin .add 104 2 105), .base (.lit 106 109),
    .base (.store 104 106), .base (.lit 109 4), .base (.bin .add 108 2 109),
    .base (.lit 110 1), .base (.store 108 110), .base (.lit 113 5),
    .base (.bin .add 112 2 113), .base (.lit 114 0), .base (.store 112 114),
    .base (.lit 117 6), .base (.bin .add 116 2 117), .base (.lit 118 0),
    .base (.store 116 118), .base (.lit 121 7), .base (.bin .add 120 2 121),
    .base (.lit 122 0), .base (.store 120 122), .base (.lit 125 8),
    .base (.bin .add 124 2 125), .base (.lit 126 1), .base (.store 124 126),
    .base (.lit 129 9), .base (.bin .add 128 2 129), .base (.lit 130 5),
    .base (.store 128 130), .base (.lit 133 10), .base (.bin .add 132 2 133),
    .base (.lit 134 1), .base (.store 132 134), .base (.lit 137 11),
    .base (.bin .add 136 2 137), .base (.lit 138 96), .base (.store 136 138),
    .base (.lit 141 12), .base (.bin .add 140 2 141), .base (.lit 142 0),
    .base (.store 140 142), .base (.lit 145 13), .base (.bin .add 144 2 145),
    .base (.lit 146 1), .base (.store 144 146), .base (.lit 149 14),
    .base (.bin .add 148 2 149), .base (.lit 150 126), .base (.store 148 150),
    .base (.lit 153 15), .base (.bin .add 152 2 153), .base (.lit 154 3),
    .base (.store 152 154), .base (.lit 157 16), .base (.bin .add 156 2 157),
    .base (.lit 158 2), .base (.store 156 158), .base (.lit 161 17),
    .base (.bin .add 160 2 161), .base (.lit 162 1), .base (.store 160 162),
    .base (.lit 165 18), .base (.bin .add 164 2 165), .base (.lit 166 0),
    .base (.store 164 166), .base (.lit 169 19), .base (.bin .add 168 2 169),
    .base (.lit 170 7), .base (.store 168 170), .base (.lit 173 20),
    .base (.bin .add 172 2 173), .base (.lit 174 8), .base (.store 172 174),
    .base (.lit 177 21), .base (.bin .add 176 2 177), .base (.lit 178 1),
    .base (.store 176 178), .base (.lit 181 22), .base (.bin .add 180 2 181),
    .base (.lit 182 4), .base (.store 180 182), .base (.lit 185 23),
    .base (.bin .add 184 2 185), .base (.lit 186 101), .base (.store 184 186),
    .base (.lit 189 24), .base (.bin .add 188 2 189), .base (.lit 190 118),
    .base (.store 188 190), .base (.lit 193 25), .base (.bin .add 192 2 193),
    .base (.lit 194 97), .base (.store 192 194), .base (.lit 197 26),
    .base (.bin .add 196 2 197), .base (.lit 198 108), .base (.store 196 198),
    .base (.lit 201 27), .base (.bin .add 200 2 201), .base (.lit 202 0),
    .base (.store 200 202), .base (.lit 205 28), .base (.bin .add 204 2 205),
    .base (.lit 206 0), .base (.store 204 206), .base (.lit 209 29),
    .base (.bin .add 208 2 209), .base (.lit 210 10), .base (.store 208 210),
    .base (.bin .sub 212 15 2), .base (.lit 213 34), .base (.bin .sub 211 212 213),
    .base (.lit 215 3), .base (.bin .add 214 211 215), .base (.lit 218 30),
    .base (.bin .add 217 2 218), .base (.lit 220 128), .base (.lit 222 127),
    .extra .band 221 214 222, .base (.bin .add 219 220 221), .base (.store 217 219),
    .base (.lit 225 31), .base (.bin .add 224 2 225), .base (.lit 227 7),
    .extra .shr 226 214 227, .base (.store 224 226), .base (.lit 230 32),
    .base (.bin .add 229 2 230), .base (.lit 231 1), .base (.store 229 231),
    .base (.lit 234 33), .base (.bin .add 233 2 234), .base (.lit 236 128),
    .base (.lit 238 127), .extra .band 237 211 238, .base (.bin .add 235 236 237),
    .base (.store 233 235), .base (.lit 241 34), .base (.bin .add 240 2 241),
    .base (.lit 243 7), .extra .shr 242 211 243, .base (.store 240 242),
    .base (.lit 246 35), .base (.bin .add 245 2 246), .base (.lit 247 0),
    .base (.store 245 247), .base (.lit 249 11), .base (.store 15 249),
    .base (.lit 252 4294967296), .base (.bin .mul 251 2 252), .base (.lit 255 1),
    .base (.bin .add 254 15 255), .base (.bin .sub 253 254 2), .base (.bin .add 250 251 253)], .ret 250⟩

def writer32 : Block :=
  ⟨[], .ret 9⟩

def writer : Program :=
  ⟨[.num, .num, .num, .num, .num, .num, .num, .unit, .num, .num, .num, .num, .num, .num,
    .num, .num, .num, .flag, .num, .num, .num, .flag, .num, .flag, .num, .num, .num, .num,
    .num, .flag, .num, .num, .num, .num, .num, .num, .unit, .num, .num, .num, .num, .flag,
    .unit, .num, .num, .num, .num, .num, .num, .unit, .num, .num, .num, .num, .flag, .num,
    .flag, .num, .unit, .num, .unit, .num, .num, .num, .flag, .num, .unit, .num, .num, .num,
    .unit, .num, .num, .num, .num, .flag, .num, .flag, .num, .unit, .num, .num, .flag, .num,
    .unit, .num, .num, .num, .num, .flag, .num, .unit, .num, .num, .num, .unit, .num, .num,
    .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit,
    .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num,
    .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit,
    .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num,
    .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit,
    .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num,
    .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit,
    .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num,
    .num, .num, .num, .num, .num, .num, .unit, .num, .num, .num, .num, .num, .num, .unit,
    .num, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num, .num, .num,
    .num, .unit, .num, .num, .num, .num, .unit, .num, .num, .num, .unit, .num, .num, .num,
    .num, .num, .num, .num],
   [writer0, writer1, writer2, writer3, writer4, writer5, writer6, writer7, writer8,
    writer9, writer10, writer11, writer12, writer13, writer14, writer15, writer16, writer17,
    writer18, writer19, writer20, writer21, writer22, writer23, writer24, writer25, writer26,
    writer27, writer28, writer29, writer30, writer31, writer32]⟩

def reference : Guest → Program
  | .interpreter => reader
  | .compiler => writer

theorem well_formed (g : Guest) : (reference g).wf = true := by
  cases g <;> decide +kernel

end Expressions.Air
