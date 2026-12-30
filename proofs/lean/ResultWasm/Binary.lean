import ResultWasm.Program
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Functional.Wasm (imports name profile vec kindByte sized wasmSection u signed)
open Functional.Wasm.Spec (Export importVector)

def signatures (o) := imports.map Prod.snd ++ (roles o).map Role.sig

def exports (o : Order) : List Export :=
  [("memory",.mem 0),("BUMP_PTR",.global 0)] ++
  match o with
  | .libraryFirst => [("result__init",.func 8),("tool__tool_main",.func 12)]
  | .toolFirst => [("tool__tool_main",.func 10),("result__init",.func 12)]

def typeVector (o) := vec (signatures o) fun t =>
  [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)

def exportVector (o) := vec (exports o) fun (nm,x) =>
  name nm ++ match x with
    | .func n => 0 :: u n
    | .mem n => 2 :: u n
    | .global n => 3 :: u n

def header (o : Order) : Bytes :=
  ([0,97,115,109,1,0,0,0] : Bytes) ++ wasmSection 1 (typeVector o) ++
  wasmSection 2 importVector ++ wasmSection 3 [5,8,9,10,11,12] ++
  wasmSection 4 [1,0x70,1,5,5] ++ wasmSection 5 [1,0,1] ++
  wasmSection 6 [1,0x7f,1,0x41,128,8,11] ++ wasmSection 7 (exportVector o) ++
  wasmSection 9 [1,2,0,0x41,0,11,0,5,8,9,10,11,12]

def opcode : Atom → UInt8
  | .get _ => 0x20 | .set _ => 0x21
  | .i32 _ => 0x41 | .i64 _ => 0x42
  | .add => 0x7c | .sub => 0x7d | .mul => 0x7e
  | .lt => 0x53 | .gt => 0x55 | .eq32 => 0x46 | .eqz => 0x45
  | .wrap => 0xa7 | .extend => 0xad
  | .read => 0x2d | .tag => 0x28 | .field _ => 0x29
  | .putTag => 0x36 | .putField => 0x37 | .write => 0x3c
  | .call _ => 0x10 | .ret => 0x0f | .exitBlock => 0x0c | .dead => 0

def immediate : Atom → Bytes
  | .get x | .set x | .call x => u x
  | .i32 n | .i64 n => signed 5 n
  | .exitBlock => [0]
  | .read | .write => [0,0]
  | .tag | .putTag => [2,0]
  | .field false => [2,4]
  | .field true | .putField => [3,4]
  | _ => []

def instructions : Script → Bytes
  | .done => []
  | .step i k => opcode i :: (immediate i ++ instructions k)
  | .block t k => [2,64] ++ instructions t ++ [11] ++ instructions k
  | .branch t f k => [4,64] ++ instructions t ++ [5] ++ instructions f ++ [11] ++ instructions k
  | .whenTrue t k => [4,64] ++ instructions t ++ [11] ++ instructions k

def fnBytes (f : Fn) : Bytes :=
  vec f.locals (fun t => [1,kindByte t]) ++ instructions f.code ++ [11]

def bodies (o v) := (roles o).map (program o v)
def payload (fs) := vec fs (fun f => sized (fnBytes f))
def encode (o : Order) (v : Version) : Bytes := header o ++ wasmSection 10 (payload (bodies o v)) ++ profile

open Functional.Wasm (Parse frame unsigned positive localGroups)

def readAtom (b : UInt8) (bs : Bytes) : Option (Atom × Bytes) := do
  match b.toNat with
  | 32 => return (← unsigned bs).map Atom.get id
  | 33 => return (← unsigned bs).map Atom.set id
  | 65 =>
    let (n,t) ← positive 5 bs
    guard (n < 2^31)
    return (.i32 n,t)
  | 66 => return (← positive 5 bs).map Atom.i64 id
  | 124 => return (.add,bs)
  | 125 => return (.sub,bs)
  | 126 => return (.mul,bs)
  | 83 => return (.lt,bs)
  | 85 => return (.gt,bs)
  | 70 => return (.eq32,bs)
  | 69 => return (.eqz,bs)
  | 167 => return (.wrap,bs)
  | 173 => return (.extend,bs)
  | 16 => return (← unsigned bs).map Atom.call id
  | 15 => return (.ret,bs)
  | 0 => return (.dead,bs)
  | _ => match b.toNat,bs with
    | 12,0::t => return (.exitBlock,t)
    | 45,0::0::t => return (.read,t)
    | 40,2::0::t => return (.tag,t)
    | 41,2::4::t => return (.field false,t)
    | 41,3::4::t => return (.field true,t)
    | 54,2::0::t => return (.putTag,t)
    | 55,3::4::t => return (.putField,t)
    | 60,0::0::t => return (.write,t)
    | _,_ => none

def expression : Nat → Parse Script
  | 0, _ | _, [] => none
  | n+1, b::bs => do
    match b.toNat with
    | 5 | 11 => return (.done,b::bs)
    | 2 =>
      let 64::a := bs | none
      let (body,11::t) ← expression n a | none
      let (k,r) ← expression n t
      return (.block body k,r)
    | 4 =>
      let 64::a := bs | none
      let (yes,d::t) ← expression n a | none
      match d.toNat with
      | 11 =>
        let (k,r) ← expression n t
        return (.whenTrue yes k,r)
      | 5 =>
        let (no,11::f) ← expression n t | none
        let (k,r) ← expression n f
        return (.branch yes no k,r)
      | _ => none
    | _ =>
      let (i,t) ← readAtom b bs
      let (k,r) ← expression n t
      return (.step i k,r)

def readFn (bs : Bytes) : Option Fn := do
  let (n,t) ← unsigned bs
  guard (n ≤ 26)
  let (k,r) ← localGroups n t
  let (c,[11]) ← expression 128 r | none
  return ⟨k,c⟩

def decode (o : Order) (raw : Bytes) : Option (List Fn) := do
  guard (raw.length ≤ 1024)
  guard (raw.take (header o).length == header o)
  let 10 :: rest := raw.drop (header o).length | none
  let (5 :: code,custom) ← frame rest | none
  guard (custom == profile)
  let (a,r) ← frame code
  let (b,s) ← frame r
  let (c,t) ← frame s
  let (d,u) ← frame t
  let (e,[]) ← frame u | none
  return [← readFn a,← readFn b,← readFn c,← readFn d,← readFn e]

theorem roundtrip (o v) :
    decode o (encode o v) = some (bodies o v) ∧ (encode o v).length = 983 := by
  cases o <;> cases v <;> decide +kernel

end ResultWasm
