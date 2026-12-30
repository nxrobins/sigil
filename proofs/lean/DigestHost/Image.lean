import DigestHost.Computation

namespace DigestHost
open Functional.Wasm (wasmSection vec name sized kindByte instruction profile)
open Functional.Wasm.Kind
open FileWrite (Op field forward Image)

def args := DirectoryHost.args

def outer (k : Kind) : Bytes :=
  let locals := [i64]
  let fn := vec locals (fun t => [1, kindByte t]) ++ args.flatMap Op.encode ++
    instruction (.call 2) ++ forward.flatMap Op.encode ++ instruction .ret ++ [11]
  let types := [([i32],[]),([i32],[i32]),([i32,i32],[i64]),([i32,i32],[i64])]
  let imports := [("sigil","fuel_decrement",0), ("sigil","alloc",1), ("ffi",k.name,2)]
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 (vec types (fun (a,b) =>
      [0x60] ++ sized (a.map kindByte) ++ sized (b.map kindByte))) ++
    wasmSection 2 (vec imports (fun (m,f,n) => name m ++ name f ++ [0] ++ Functional.Wasm.u n)) ++
    wasmSection 3 [1,3] ++ wasmSection 4 [1,112,1,1,1] ++ wasmSection 5 [1,0,1] ++
    wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
      name "tool__tool_main" ++ [0,3]) ++
    wasmSection 9 [1,2,0,65,0,11,0,1,3] ++ wasmSection 10 (1 :: sized fn) ++ profile

def declaration (k : Kind) : Bytes :=
  field "ffi" ++ field k.name ++ [1,2,0,0,0,0,1,0,1,1,0,0,0,1,2,2,0,0,0] ++
    field "guest" ++ [2] ++ field "instrumentation" ++ [1]

def descriptor : Bytes :=
  HostEffects.head "research-digest" 2 ++
  field "guest" ++ [3,0,2] ++ field "instrumentation" ++ [2,0,2] ++
  [2,0,0,0] ++ declaration .sha256 ++ declaration .sha512

def template (k : Kind) : Image := ⟨CsvRead.inner,outer k,descriptor,"tool__tool_main"⟩

structure Suite where
  short : Image
  long : Image
  deriving DecidableEq

def standard : Suite := ⟨template .sha256,template .sha512⟩
def Suite.image (s : Suite) : Kind → Image
  | .sha256 => s.short
  | .sha512 => s.long

theorem fixed (k) : standard.image k = template k := by cases k <;> rfl

theorem separate (k : Kind) :
    HostEffects.classify k.name 2 = none ∧
    (⟨k.name,2,none⟩ : HostEffects.Import) ∈ HostEffects.inventory ∧
    descriptor ≠ HostEffects.installed := by cases k <;> decide +kernel

theorem distinct {k l : Kind} (same : template k = template l) : k = l := by
  have eq : outer k = outer l := congrArg Image.executable same
  have byte (x : Kind) : (outer x)[87]? = some (if x = .sha256 then 50 else 53) := by
    cases x <;> rfl
  have h := congrArg (fun xs : Bytes => xs[87]?) eq
  simp only [byte] at h
  cases k <;> cases l <;> simp_all

def arguments (p n : Int32) : Option (FileWrite.Slice × FileWrite.Frame) := do
  let g ← FileWrite.execute (FileWrite.initialFrame p n) args
  let [.narrow len,.narrow path] := g.stack | none
  return (⟨path,len⟩,{g with stack := []})

theorem stack (p n : Int32) :
    ∃ g, arguments p n = some (⟨p,n⟩,g) ∧ ∀ v, FileWrite.returned g v = some v :=
  DirectoryHost.stack p n

end DigestHost
