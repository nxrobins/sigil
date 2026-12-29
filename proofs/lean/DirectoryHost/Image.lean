import DirectoryHost.Sort

namespace DirectoryHost
open Functional.Wasm (wasmSection vec name sized kindByte instruction profile)
open Functional.Wasm.Kind
open FileWrite (Op field forward Image)

def args : List Op := [.get 0,.get 1]

def outer : Bytes :=
  let locals := [i64]
  let fn := vec locals (fun t => [1, kindByte t]) ++ args.flatMap Op.encode ++
    instruction (.call 2) ++ forward.flatMap Op.encode ++ instruction .ret ++ [11]
  let types := [([i32],[]),([i32],[i32]),([i32,i32],[i64]),([i32,i32],[i64])]
  let imports := [("sigil","fuel_decrement",0), ("sigil","alloc",1), ("ffi","fs_list",2)]
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 (vec types (fun (a,b) =>
      [0x60] ++ sized (a.map kindByte) ++ sized (b.map kindByte))) ++
    wasmSection 2 (vec imports (fun (m,f,n) => name m ++ name f ++ [0] ++ Functional.Wasm.u n)) ++
    wasmSection 3 [1,3] ++ wasmSection 4 [1,112,1,1,1] ++ wasmSection 5 [1,0,1] ++
    wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
      name "tool__tool_main" ++ [0,3]) ++
    wasmSection 9 [1,2,0,65,0,11,0,1,3] ++ wasmSection 10 (1 :: sized fn) ++ profile

def domains : List (String × UInt8 × UInt8 × UInt8) :=
  [("entries",0,2,0),("guest",3,2,2),("handle",0,2,2),
   ("instrumentation",2,2,1),("namespace",0,2,2),("read-grants",0,2,0)]

def descriptor : Bytes :=
  HostEffects.head "research-unix-list" 6 ++
  domains.flatMap (fun (d,k,l,_) => field d ++ [k,0,l]) ++
  [1,0,0,0] ++ field "ffi" ++ field "fs_list" ++
  [1,2,0,0,0,0,1,0,1,1,0,0,0,1,2,6,0,0,0] ++
  domains.flatMap (fun (d,_,_,m) => field d ++ [m])

def template : Image := ⟨CsvRead.inner,outer,descriptor,"tool__tool_main"⟩

theorem separate :
    HostEffects.classify "fs_list" 2 = none ∧
    (⟨"fs_list",2,none⟩ : HostEffects.Import) ∈ HostEffects.inventory ∧
    descriptor ≠ HostEffects.installed := by decide +kernel

def arguments (p n : Int32) : Option (FileWrite.Slice × FileWrite.Frame) := do
  let g ← FileWrite.execute (FileWrite.initialFrame p n) args
  let [.narrow len,.narrow path] := g.stack | none
  return (⟨path,len⟩,{g with stack := []})

theorem stack (p n : Int32) :
    ∃ g, arguments p n = some (⟨p,n⟩,g) ∧ ∀ v, FileWrite.returned g v = some v :=
  ⟨_,rfl,fun _ => rfl⟩

end DirectoryHost
