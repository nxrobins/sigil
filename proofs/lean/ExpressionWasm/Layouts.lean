import ExpressionWasm.Blocks

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def operations (p : Program) (i : Nat) : List Ins :=
  ((p.blocks[i]?.map Block.ops).getD []).flatMap emit

def chunk (p : Program) (i : Nat) (tail : Code) := (operations p i).foldr Code.op tail

def ret (x : Nat) : Code := .op (.basic (.get x)) (.op (.basic .ret) .stop)
def back (n : Nat) : Code := .op (.basic (.br n)) .stop

def cycle (p : Program) (i x : Nat) (body next : Code) : Code :=
  .block (.loop (chunk p i (.op (.basic (.get x)) (.op (.basic .eqz) (.op (.basic (.brIf 1)) body)))) .stop) next

def test (x : Nat) (a b k : Code) : Code := .op (.basic (.get x)) (.cond a b k)

-- Code proposals use the checked operand lists. Control structure
-- is checked independently against both the module and every AIR exit.
def interpreterCode : Code :=
  let c := chunk reader.meter
  let lp := cycle reader.meter
  let fail := ret 7
  let sign := c 52 (test 111 (c 53 .stop) (c 54 .stop) (c 55 (ret 116)))
  let digits := c 49 (lp 50 102 (c 51 (back 0)) sign)
  let number := c 46 (test 87 (c 47 .stop) (c 48 .stop) digits)
  let answer := c 42 (lp 44 81 (c 45 (back 0)) .stop)
  let finishCode := c 3 (test 77 answer (c 43 fail) number)
  let push := c 20 (lp 39 71 (c 40 (back 0)) (c 41 (back 1)))
  let finalOp := c 36 (test 65 (c 37 .stop) (c 38 fail) .stop)
  let bor := c 34 (test 63 (c 35 .stop) finalOp .stop)
  let band := c 32 (test 61 (c 33 .stop) bor .stop)
  let mul := c 30 (test 59 (c 31 .stop) band .stop)
  let sub := c 28 (test 57 (c 29 .stop) mul .stop)
  let add := c 26 (test 55 (c 27 .stop) sub .stop)
  let left := c 23 (lp 24 50 (c 25 (back 0)) add)
  let binaryOp := c 19 (test 46 (c 21 fail) (c 22 .stop) left)
  let dispatch := c 17 (test 42 (c 18 .stop) binaryOp push)
  let right := c 14 (lp 15 36 (c 16 (back 0)) dispatch)
  let operator := c 5 (test 32 (c 12 fail) (c 13 .stop) right)
  let copy := c 8 (lp 9 26 (c 10 (back 0)) (c 11 (back 1)))
  let literal := c 4 (test 21 (c 6 fail) (c 7 .stop) copy)
  c 0 (lp 1 15 (c 2 (test 19 literal operator .stop)) finishCode)

def compilerCode : Code :=
  let c := chunk writer.meter
  let lp := cycle writer.meter
  let fail := ret 9
  let finishCode := c 3 (test 89 (c 31 (ret 250)) (c 32 fail) (.op .unreachable .stop))
  let second := c 27 (test 82 (c 29 fail) (c 30 .stop) .stop)
  let choose := c 25 (test 77 (c 26 .stop) second (c 28 (back 2)))
  let binaryOp := c 19 (test 75 (c 23 fail) (c 24 .stop) choose)
  let unaryOp := c 18 (test 64 (c 20 .stop) (c 21 .stop) (c 22 (back 2)))
  let dispatch := c 17 (test 56 unaryOp binaryOp .stop)
  let operator := c 5 (test 54 (c 15 fail) (c 16 .stop) dispatch)
  let encode := c 11 (lp 12 41 (c 13 (back 0)) (c 14 (back 1)))
  let read := c 8 (lp 9 29 (c 10 (back 0)) encode)
  let literal := c 4 (test 23 (c 6 fail) (c 7 .stop) read)
  c 0 (lp 1 17 (c 2 (test 21 literal operator .stop)) finishCode)

def body (g : Guest) : Body :=
  ⟨((reference g).slots.drop 2).map kind,
    match g with | .interpreter => interpreterCode | .compiler => compilerCode⟩

def peel : Nat → Code → Code
  | 0,c => c
  | n+1,.op _ k => peel n k
  | _,_ => .stop

def hint (p : Program) (i : Nat) (c : PC) (skip : Nat) : Hint :=
  ⟨⟨peel (operations p i).length c.code,c.labels⟩,skip⟩

-- Build finite proof hints from a spanning tree. The checker independently
-- checks every successor including all joins and backward branches.
def edge (h : Hint) (yes : Bool := true) : PC :=
  let ls := h.tail.labels
  match h.tail.code with
  | .op (.basic (.get _)) (.cond a b k) => ⟨if yes then a else b,⟨k,k⟩::ls⟩
  | .op (.basic (.get _)) (.op (.basic .eqz) (.op (.basic (.brIf d)) k)) =>
    if yes then ⟨k,ls⟩ else ((jump d ls).bind (advance h.skip)).getD ⟨.stop,[]⟩
  | _ => (advance h.skip h.tail).getD ⟨.stop,[]⟩

def readerLayout : Layout :=
  let h := hint reader.meter
  let b0 := h 0 ⟨(body .interpreter).code,[]⟩ 2
  let b1 := h 1 (edge b0 true) 0
  let b2 := h 2 (edge b1 true) 0
  let b3 := h 3 (edge b1 false) 0
  let b4 := h 4 (edge b2 true) 0
  let b5 := h 5 (edge b2 false) 0
  let b42 := h 42 (edge b3 true) 2
  let b43 := h 43 (edge b3 false) 0
  let b6 := h 6 (edge b4 true) 0
  let b7 := h 7 (edge b4 false) 1
  let b12 := h 12 (edge b5 true) 0
  let b13 := h 13 (edge b5 false) 1
  let b44 := h 44 (edge b42 true) 1
  let b8 := h 8 (edge b7 true) 2
  let b14 := h 14 (edge b13 true) 2
  let b45 := h 45 (edge b44 true) 2
  let b46 := h 46 (edge b44 false) 0
  let b9 := h 9 (edge b8 true) 0
  let b15 := h 15 (edge b14 true) 0
  let b47 := h 47 (edge b46 true) 1
  let b48 := h 48 (edge b46 false) 1
  let b10 := h 10 (edge b9 true) 2
  let b11 := h 11 (edge b9 false) 2
  let b16 := h 16 (edge b15 true) 2
  let b17 := h 17 (edge b15 false) 0
  let b49 := h 49 (edge b47 true) 2
  let b18 := h 18 (edge b17 true) 1
  let b19 := h 19 (edge b17 false) 0
  let b50 := h 50 (edge b49 true) 0
  let b20 := h 20 (edge b18 true) 2
  let b21 := h 21 (edge b19 true) 0
  let b22 := h 22 (edge b19 false) 1
  let b51 := h 51 (edge b50 true) 2
  let b52 := h 52 (edge b50 false) 0
  let b39 := h 39 (edge b20 true) 0
  let b23 := h 23 (edge b22 true) 2
  let b53 := h 53 (edge b52 true) 1
  let b54 := h 54 (edge b52 false) 1
  let b40 := h 40 (edge b39 true) 2
  let b41 := h 41 (edge b39 false) 2
  let b24 := h 24 (edge b23 true) 0
  let b55 := h 55 (edge b53 true) 0
  let b25 := h 25 (edge b24 true) 2
  let b26 := h 26 (edge b24 false) 0
  let b27 := h 27 (edge b26 true) 2
  let b28 := h 28 (edge b26 false) 0
  let b29 := h 29 (edge b28 true) 3
  let b30 := h 30 (edge b28 false) 0
  let b31 := h 31 (edge b30 true) 4
  let b32 := h 32 (edge b30 false) 0
  let b33 := h 33 (edge b32 true) 5
  let b34 := h 34 (edge b32 false) 0
  let b35 := h 35 (edge b34 true) 6
  let b36 := h 36 (edge b34 false) 0
  let b37 := h 37 (edge b36 true) 7
  let b38 := h 38 (edge b36 false) 0
  [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,
   b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,
   b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,
   b48,b49,b50,b51,b52,b53,b54,b55]

def writerLayout : Layout :=
  let h := hint writer.meter
  let b0 := h 0 ⟨(body .compiler).code,[]⟩ 2
  let b1 := h 1 (edge b0 true) 0
  let b2 := h 2 (edge b1 true) 0
  let b3 := h 3 (edge b1 false) 0
  let b4 := h 4 (edge b2 true) 0
  let b5 := h 5 (edge b2 false) 0
  let b31 := h 31 (edge b3 true) 0
  let b32 := h 32 (edge b3 false) 0
  let b6 := h 6 (edge b4 true) 0
  let b7 := h 7 (edge b4 false) 1
  let b15 := h 15 (edge b5 true) 0
  let b16 := h 16 (edge b5 false) 1
  let b8 := h 8 (edge b7 true) 2
  let b17 := h 17 (edge b16 true) 0
  let b9 := h 9 (edge b8 true) 0
  let b18 := h 18 (edge b17 true) 0
  let b19 := h 19 (edge b17 false) 0
  let b10 := h 10 (edge b9 true) 2
  let b11 := h 11 (edge b9 false) 2
  let b20 := h 20 (edge b18 true) 1
  let b21 := h 21 (edge b18 false) 1
  let b23 := h 23 (edge b19 true) 0
  let b24 := h 24 (edge b19 false) 1
  let b12 := h 12 (edge b11 true) 0
  let b22 := h 22 (edge b20 true) 2
  let b25 := h 25 (edge b24 true) 0
  let b13 := h 13 (edge b12 true) 2
  let b14 := h 14 (edge b12 false) 2
  let b26 := h 26 (edge b25 true) 1
  let b27 := h 27 (edge b25 false) 0
  let b28 := h 28 (edge b26 true) 2
  let b29 := h 29 (edge b27 true) 0
  let b30 := h 30 (edge b27 false) 2
  [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,
   b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,
   b32]

def layout : Guest → Layout
  | .interpreter => readerLayout
  | .compiler => writerLayout

theorem verified (g : Guest) : verify (reference g).meter (layout g) (body g) = true := by
  cases g <;> decide +kernel

end ExpressionWasm
