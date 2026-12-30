import BufferWasm.Blocks

namespace BufferWasm
open BufferCore

def operations (p : Program) (i : Nat) : List Ins :=
  ((p.blocks[i]?.map Block.ops).getD []).flatMap emit

def chunk (p : Program) (i : Nat) (tail : Code) := (operations p i).foldr Code.op tail

def ret (x : Nat) : Code := .op (.get x) (.op .ret .stop)
def back : Code := .op (.br 0) .stop

def cycle (p : Program) (i x : Nat) (body next : Code) : Code :=
  .block (.loop (chunk p i (.op (.get x) (.op .eqz (.op (.brIf 1) body)))) .stop) next

def test (x : Nat) (a b k : Code) : Code := .op (.get x) (.cond a b k)

def instructions (t : Tool) : Code :=
  let p := t.program.meter
  let c := chunk p
  let loopAt := cycle p
  match t with
  | .reverse => c 0 (loopAt 1 4 (c 2 back) (c 3 (ret 13)))
  | .upper =>
    let lower := test 9 (c 7 .stop) (c 8 .stop) .stop
    let main := test 7 (c 4 lower) (c 5 .stop) (c 6 back)
    c 0 (loopAt 1 4 (c 2 main) (c 3 (ret 20)))
  | .sort =>
    let inner := loopAt 17 91 (c 18 back) (c 19 back)
    let output := loopAt 14 66 (c 15 inner) (c 16 (ret 97))
    let last := test 43 (c 12 .stop) (c 13 .stop) .stop
    let mid := test 29 (c 10 .stop) (c 11 last) .stop
    let first := test 19 (c 7 .stop) (c 8 mid) (c 9 back)
    let count := loopAt 4 12 (c 5 first) (c 6 output)
    c 0 (loopAt 1 5 (c 2 back) (c 3 count))

def body (t : Tool) : Body :=
  ⟨(t.program.meter.types.drop 2).map kind,instructions t⟩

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
  | .op (.get _) (.cond a b k) => ⟨if yes then a else b,⟨k,k⟩::ls⟩
  | .op (.get _) (.op .eqz (.op (.brIf d) k)) =>
    if yes then ⟨k,ls⟩ else (jump d ls).getD ⟨.stop,[]⟩
  | _ => (advance h.skip h.tail).getD ⟨.stop,[]⟩

def layout (t : Tool) : Layout :=
  let h := hint t.program.meter
  let a := h 0 ⟨(body t).code,[]⟩ 2
  let b := h 1 (edge a true) 0
  match t with
  | .reverse => [a,b,h 2 (edge b true) 2,h 3 (edge b false) 0]
  | .upper =>
    let c := h 2 (edge b true) 0
    let e := h 4 (edge c true) 0
    let f := h 5 (edge c false) 1
    [a,b,c,h 3 (edge b false) 0,e,f,h 6 (edge f true) 2,
      h 7 (edge e true) 2,h 8 (edge e false) 2]
  | .sort =>
    let d := h 3 (edge b false) 2
    let e := h 4 (edge d true) 0
    let f := h 5 (edge e true) 0
    let g := h 6 (edge e false) 2
    let j := h 7 (edge f true) 1
    let k := h 8 (edge f false) 0
    let m := h 11 (edge k false) 0
    let n := h 14 (edge g true) 0
    let o := h 15 (edge n true) 2
    let q := h 17 (edge o true) 0
    [a,b,h 2 (edge b true) 2,d,e,f,g,j,k,h 9 (edge j true) 2,
      h 10 (edge k true) 2,m,h 12 (edge m true) 3,h 13 (edge m false) 3,
      n,o,h 16 (edge n false) 0,q,h 18 (edge q true) 2,h 19 (edge q false) 2]

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem verified (t : Tool) : verify t.program.meter (layout t) (body t) = true := by
  cases t <;> decide +kernel

end BufferWasm
