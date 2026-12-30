import CodecWasm.Typing
import CodecWasm.Outcome

namespace CodecWasm
open Functional.Wasm (Bytes Kind imports profile)
open Functional.Wasm.Spec (pilot External)
open Codec (Tool Byte)

set_option maxRecDepth 8192

abbrev Hosts := List (String × String × List Kind × List Kind)

def bindings : Option Hosts :=
  pilot.imports.mapM fun (name,field,i) => do
    let signature ← types[i]?
    return (name,field,signature.args,signature.results)

def findExport (name : String) : Option External :=
  (exports.find? (fun e => e.1 == name)).map Prod.snd

structure Request where
  selection : Bytes
  outer : Bytes
  field : String
  custom : Bytes
  hosts : Hosts
deriving DecidableEq

-- The expected embedding is specified separately from binary recognition.
-- A logical invocation fixes the inner ring, export, custom section and
-- host signatures. This carries no capability or permission.
def selection : Bytes := [0,9] ++ declarations

def expected : Request :=
  ⟨selection,[],"tool__tool_main",profile,
    imports.map fun (field,s) => ("sigil",field,s.args,s.results)⟩

def bindEntry (q : Request) : Bool :=
  q.selection == selection && q.outer.isEmpty && q.custom == profile &&
  bindings == some q.hosts &&
  (match findExport "memory",findExport "BUMP_PTR",findExport q.field with
   | some (.mem 0),some (.global 0),some (.func 9) => true
   | _,_,_ => false)

theorem bound_iff (q : Request) : bindEntry q = true ↔ q = expected := by
  rcases q with ⟨sel,outer,field,custom,hosts⟩
  have h : bindings = some expected.hosts := rfl
  have m : findExport "memory" = some (.mem 0) := rfl
  have g : findExport "BUMP_PTR" = some (.global 0) := rfl
  simp only [bindEntry,h,m,g,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Option.some.injEq]
  constructor
  · rintro ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,ok⟩
    by_cases nm : field = "tool__tool_main"
    · subst field; rfl
    by_cases mem : field = "memory"
    · subst field; contradiction
    by_cases bump : field = "BUMP_PTR"
    · subst field; contradiction
    simp [findExport,exports,Ne.symm nm,Ne.symm mem,Ne.symm bump] at ok
  · intro same
    cases same
    exact ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def launch (t : Tool) (raw : Bytes) (q : Request) (xs : Array Byte) (b : Nat) : Option (Body × VM) := do
  guard (bindEntry q ∧ xs.size ≤ t.limit)
  let d ← parse raw
  guard (valid d && decide (d = candidate t))
  return (d.auxiliary,beginAt d.main xs b)

theorem launch_exact {t : Tool} {raw} (decoded : parse raw = some (candidate t))
    (q xs b) : launch t raw q xs b =
      if q = expected ∧ xs.size ≤ t.limit then some (callee t,machine t xs b) else none := by
  simp only [launch,bound_iff,decoded]
  split
  · rename_i ok
    simp [guard,ok,machine,typed_tools]
  · rename_i bad
    simp only [guard,if_neg bad]
    rfl

theorem installation {t : Tool} (xs : Array Byte) (b : Nat) (hx : xs.size ≤ t.limit) :
    (install xs b).bump = pilot.initial + xs.size ∧
    (install xs b).bump ≤ pilot.pages * 65536 ∧
    (∀ i, i < xs.size → some ((install xs b).page (pilot.initial+i)) = xs[i]?) ∧
    (∀ a, a < pilot.initial ∨ (install xs b).bump ≤ a → (install xs b).page a = 0) := by
  refine ⟨rfl,Nat.le_trans (Nat.le_add_right ..) (validPointer hx).1,?_,?_⟩
  · intro i hi
    simp [install,pilot,Array.getElem?_eq_getElem hi]; omega
  · intro a ha
    simp only [pilot,install] at ha ⊢
    split
    · rfl
    rw [Array.getElem?_eq_none (by omega)]
    rfl

end CodecWasm
