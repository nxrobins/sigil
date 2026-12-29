import BufferWasm.Typing

namespace BufferWasm
open Functional.Wasm (Bytes Kind imports profile)
open Functional.Wasm.Spec (Shape pilot External functionAt)
open BufferCore (Tool)

abbrev Hosts := List (String × String × List Kind × List Kind)

def bindings (d : Shape) : Option Hosts :=
  d.imports.mapM fun (name,field,i) => do
    let signature ← d.types[i]?
    return (name,field,signature.args,signature.results)

def lookup (d : Shape) (name : String) : Option External :=
  (d.exports.find? (fun e => e.1 == name)).map Prod.snd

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
def expected : Request :=
  ⟨Functional.Wasm.entry,[],"tool__tool_main",profile,
    imports.map fun (field,s) => ("sigil",field,s.args,s.results)⟩

def bindEntry (d : Shape) (q : Request) : Bool :=
  q.selection == Functional.Wasm.entry && q.outer.isEmpty && q.custom == profile &&
  bindings d == some q.hosts &&
  (match lookup d "memory",lookup d "BUMP_PTR",lookup d q.field with
   | some (.mem 0),some (.global 0),some (.func 8) => true
   | _,_,_ => false)

theorem bound_iff (q : Request) : bindEntry pilot q = true ↔ q = expected := by
  rcases q with ⟨sel,outer,field,custom,hosts⟩
  have h : bindings pilot = some expected.hosts := rfl
  have m : lookup pilot "memory" = some (.mem 0) := rfl
  have g : lookup pilot "BUMP_PTR" = some (.global 0) := rfl
  simp only [bindEntry,h,m,g,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Option.some.injEq]
  constructor
  · rintro ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,ok⟩
    by_cases nm : field = "tool__tool_main"
    · subst field; rfl
    by_cases mem : field = "memory"
    · subst field; contradiction
    by_cases bump : field = "BUMP_PTR"
    · subst field; contradiction
    simp [lookup,pilot,Ne.symm nm,Ne.symm mem,Ne.symm bump] at ok
  · intro same
    cases same
    exact ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def launch (raw : Bytes) (q : Request) (xs : Array UInt8) (b : Nat) : Option VM := do
  guard (bindEntry pilot q ∧ xs.size ≤ 4096)
  let d ← parse raw
  guard (valid d)
  return beginAt d xs b

theorem launch_exact {t : Tool} {raw} (decoded : parse raw = some (body t))
    (q xs b) : launch raw q xs b =
      if q = expected ∧ xs.size ≤ 4096 then some (machine t xs b) else none := by
  simp only [launch,bound_iff,decoded]
  split
  · rename_i ok
    simp [guard,ok,machine,typed_tools]
  · rename_i bad
    simp only [guard,if_neg bad]
    rfl

theorem installation (xs : Array UInt8) (b : Nat) (hx : xs.size ≤ 4096) :
    (install xs b).bump = pilot.initial + xs.size ∧
    (install xs b).bump ≤ pilot.pages * 65536 ∧
    (∀ i, i < xs.size → some ((install xs b).page (pilot.initial+i)) = xs[i]?) ∧
    (∀ a, a < pilot.initial ∨ (install xs b).bump ≤ a → (install xs b).page a = 0) := by
  refine ⟨rfl,by simp [install,pilot]; omega,?_,?_⟩
  · intro i hi
    simp [install,pilot,Array.getElem?_eq_getElem hi]; omega
  · intro a ha
    simp only [pilot,install] at ha ⊢
    split
    · rfl
    rw [Array.getElem?_eq_none (by omega)]
    rfl

end BufferWasm
