import DigestHost.Witness

namespace SolverHost
abbrev Bytes := List UInt8
open Functional.Wasm (wasmSection vec name sized kindByte instruction profile)
open Functional.Wasm.Kind
open FileWrite (Op field forward Image)

/-- The stdlib wrapper forwards the scalar, the tool entry first pays one unit. -/
def body (charge : Bool) (callee : Nat) : Bytes :=
  vec [i64] (fun t => [1, kindByte t]) ++
    (if charge then instruction (.const32 1) ++ instruction (.call 0) else []) ++
    DirectoryHost.args.flatMap Op.encode ++ instruction (.call callee) ++
    forward.flatMap Op.encode ++ instruction .ret ++ [11]

def outer : Bytes :=
  let types := [([i32],[]),([i32],[i32]),([i32,i32],[i64]),([i32,i32],[i64]),([i32,i32],[i64])]
  let imports := [("sigil","fuel_decrement",0),("sigil","alloc",1),("ffi","z3_check",2)]
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 (vec types (fun (a,b) =>
      [0x60] ++ sized (a.map kindByte) ++ sized (b.map kindByte))) ++
    wasmSection 2 (vec imports (fun (m,f,n) => name m ++ name f ++ [0] ++ Functional.Wasm.u n)) ++
    wasmSection 3 [2,3,4] ++ wasmSection 4 [1,112,1,2,2] ++ wasmSection 5 [1,0,1] ++
    wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([4] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
      name "z3__check" ++ [0,3] ++ name "tool__tool_main" ++ [0,4]) ++
    wasmSection 9 [1,2,0,65,0,11,0,2,3,4] ++
    wasmSection 10 (2 :: sized (body false 2) ++ sized (body true 3)) ++ profile

def domains : List (String × UInt8 × UInt8) :=
  [("guest",3,0),("instrumentation",2,1),("solver",0,2),("z3-grants",0,0)]

def descriptor : Bytes :=
  HostEffects.head "research-solver" 4 ++
  domains.flatMap (fun (d,k,_) => field d ++ [k,0,2]) ++
  [1,0,0,0] ++ field "ffi" ++ field "z3_check" ++
  [1,2,0,0,0,0,1,0,1,1,0,0,0,1,2,4,0,0,0] ++
  domains.flatMap (fun (d,_,mode) => field d ++ [mode])

def template : Image := ⟨CsvRead.inner,outer,descriptor,"tool__tool_main"⟩

theorem separate :
    HostEffects.classify "z3_check" 2 = none ∧ descriptor ≠ HostEffects.installed ∧
    template.entry ≠ "z3__check" := by decide +kernel

/-- Index into the research models, never used to enable an import. -/
inductive Model where
  | original (f : HostEffects.Family) | directory | digest (k : DigestHost.Kind) | solver
  deriving DecidableEq, Repr

def select (enabled : Bool) (moduleName n : String) (arity : Nat) : Option Model := do
  guard (moduleName = "ffi")
  if let some family := HostEffects.classify n arity then return .original family
  guard (arity = 2)
  match n with
  | "fs_list" => return .directory
  | "crypto_sha256" => return .digest .sha256
  | "crypto_sha512" => return .digest .sha512
  | "z3_check" => guard enabled; return .solver
  | _ => none

theorem partition :
    (HostEffects.inventory.map HostEffects.Import.name).Nodup ∧
    HostEffects.inventory.length = 15 ∧
    (HostEffects.inventory.filter fun op => (select true "ffi" op.name op.arity).isNone) = [] ∧
    (HostEffects.inventory.filter fun op => (select false "ffi" op.name op.arity).isNone) =
      [⟨"z3_check",2,none⟩] := by decide +kernel

theorem gated {s m n a} : select s m n a = some .solver ↔
    m = "ffi" ∧ n = "z3_check" ∧ a = 2 ∧ s = true := by
  by_cases f : m = "ffi"
  · subst m
    by_cases z : n = "z3_check"
    · subst n
      have no : HostEffects.classify "z3_check" a = none := by
        simp [HostEffects.classify,HostEffects.inventory]
      simp [select,no,guard,failure]
      split <;> cases s <;> simp_all
    · simp [select,guard,failure]
      (repeat' split) <;> simp_all
  · simp [select,guard,failure,f]

end SolverHost
