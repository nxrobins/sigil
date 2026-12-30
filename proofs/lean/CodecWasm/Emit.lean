import CodecWasm.Binary

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Functional.Wasm (Kind)

def kind (t : Nat) : Kind := if t = 0 then .i64 else .i32

def ins : Binary → Ins
  | .add => .add
  | .mul => .mul
  | .sub => .sub
  | .div => .divS
  | .eq => .eq
  | .lt => .ltS
  | .gt => .gtS
  | .ge => .geS
  | .le => .leS

def emit : Op → List Ins
  | .lit i x => [.long x,.set i]
  | .copy i j => [.get j,.set i]
  | .bin o i j k => [.get j,.get k,ins o,.set i]
  | .load i j => [.get j,.wrap,.load8,.extend,.set i]
  | .store i j => [.get i,.wrap,.get j,.store8]
  | .alloc i j => [.get j,.wrap,.call 4,.extend,.set i]
  | .call i f j => [.get j,.call (8+f),.set i]
  | .pay => [.int 1,.call 0]

def chunk (b : Block) (tail : Code) := (b.ops.flatMap emit).foldr Code.op tail

-- Generate candidates only. The byte comparison, typing, helper runs
-- and graph checker establish the properties of the actual programs.
def tree (p : Fn) : Nat → Nat → Option Nat → Option Nat → Code
  | 0,_,_,_ => .op .unreachable .stop
  | k+1,i,join,back =>
    if join = some i then .stop else
    match p.blocks[i]? with
    | none => .op .unreachable .stop
    | some b =>
      match b.exit with
      | .ret x => chunk b (.op (.get x) (.op .ret .stop))
      | .jump j =>
        chunk b (if back = some j then .op (.br 0) .stop else tree p k j join back)
      | .branch x y n m =>
        let endAt := if m = 0 then none else some (m-1)
        let next := if m = 0 then Code.op .unreachable .stop else tree p k (m-1) join back
        chunk b (.op (.get x) (.cond (tree p k y endAt back) (tree p k n endAt back) next))
      | .loop x y n =>
        let body := tree p k y none (some i)
        let header := chunk b (.op (.get x) (.op .eqz (.op (.brIf 1) body)))
        .block (.loop header .stop) (tree p k n join back)

def lower (p : Fn) (arity : Nat) : Body :=
  ⟨(p.slots.drop arity).map kind,tree p 64 0 none none⟩

def candidate (t : Tool) : Image :=
  ⟨lower (helper t) 1,lower (entry t).meter 2⟩

end CodecWasm
