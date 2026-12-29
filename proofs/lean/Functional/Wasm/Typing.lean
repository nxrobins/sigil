import Functional.Wasm.Module

namespace Functional.Wasm.Spec

open Kind
abbrev Types := List Kind
abbrev Labels := List Types

/-- Expand imported and defined function type indices in module order.
    Every type here is a closed, final, nonrecursive numeric signature. -/
def functionAt (d : Shape) (x : Nat) : Option Signature := do
  let indices := d.imports.map (·.2.2) ++ [d.functionType]
  let ty ← indices[x]?
  d.types[ty]?

/-- Instr_ok (2.3), with only the rules used in the pilot. The operand
    stack grows to the right as in the standard. All numeric locals are SET
    from entry, so the context update after a set leaves the types unchanged. -/
inductive InstrOK (d : Shape) (ls : Types) (labels : Labels) : Inst → Types → Types → Prop where
  | number {i a b} : scalar i = some (a,b) → InstrOK d ls labels i a b
  | get {x t} : ls[x]? = some t → InstrOK d ls labels (.get x) [] [t]
  | set {x t} : ls[x]? = some t → InstrOK d ls labels (.set x) [t] []
  | call {x t} : functionAt d x = some t → InstrOK d ls labels (.call x) t.args t.results
  | load (memarg : 2^0 ≤ 8/8 ∧ 0 < 2^32) : InstrOK d ls labels .load8 [i32] [i32]
  | br {x ts out} : labels[x]? = some ts → InstrOK d ls labels (.br x) ts out
  | brIf {x ts} : labels[x]? = some ts → InstrOK d ls labels (.brIf x) (ts ++ [i32]) ts
  | ret {out} : InstrOK d ls labels .ret [i64] out

/-- Instrs_ok/empty, frame and seq, specialized to the empty block
    signature. The function label is distinct from all inner labels. -/
inductive InstrsOK (d : Shape) (ls : Types) : Labels → Code → Types → Types → Prop where
  | empty {labels stack} : InstrsOK d ls labels .stop stack stack
  | seq {labels i k a b r} (below : Types) :
      InstrOK d ls labels i a b → InstrsOK d ls labels k (below ++ b) r →
      InstrsOK d ls labels (.op i k) (below ++ a) r
  | block {labels inner next r} :
      InstrsOK d ls ([]::labels) inner [] [] → InstrsOK d ls labels next [] r →
      InstrsOK d ls labels (.block inner next) [] r
  | loop {labels inner next r} :
      InstrsOK d ls ([]::labels) inner [] [] → InstrsOK d ls labels next [] r →
      InstrsOK d ls labels (.loop inner next) [] r
  | cond {labels t f next r} :
      InstrsOK d ls ([]::labels) t [] [] → InstrsOK d ls ([]::labels) f [] [] →
      InstrsOK d ls labels next [] r → InstrsOK d ls labels (.cond t f next) [i32] r

def Framed (ls : Types) (labels : Labels) (i : Inst) (a b : Types) : Prop :=
  ∃ below args results, InstrOK pilot ls labels i args results ∧
    a = below ++ args ∧ b = below ++ results

theorem stack_sound {ls a b : Types} {i : Inst} (labels : Labels)
    (h : stackStep ls a i = some b) : Framed ls labels i a.reverse b.reverse := by
  cases i with
  | get x =>
    cases hg : ls[x]? with
    | none => simp [stackStep,hg] at h
    | some t =>
      simp [stackStep,hg] at h
      subst b
      exact ⟨a.reverse, [], [t], .get hg, by simp, List.reverse_cons⟩
  | set x =>
    cases a with
    | nil => contradiction
    | cons t a =>
      by_cases he : ls[x]? = some t
      · have eq : a = b := by simpa [stackStep,he,guard] using h
        subst b
        exact ⟨a.reverse,[t],[],.set he,List.reverse_cons,by simp⟩
      · simp [stackStep,guard,he] at h
        cases h
  | call x =>
    cases x with
    | succ => contradiction
    | zero =>
      cases a with
      | nil => contradiction
      | cons k a =>
        cases k with
        | i64 => contradiction
        | i32 =>
          have eq : a = b := Option.some.inj h
          subst b
          exact ⟨a.reverse,[i32],[],.call (t := ⟨[i32],[]⟩) rfl,List.reverse_cons,by simp⟩
  | load8 =>
    cases a with
    | nil => contradiction
    | cons k a =>
      cases k with
      | i64 => contradiction
      | i32 =>
        have eq : i32 :: a = b := Option.some.inj h
        subst b
        exact ⟨a.reverse,[i32],[i32],.load (by decide),List.reverse_cons,List.reverse_cons⟩
  | br | brIf | ret => contradiction
  | const32 | const64 =>
    simp [stackStep] at h
    subst b
    refine ⟨a.reverse,[],[_],.number rfl,by simp,List.reverse_cons⟩
  | add | mul | eq | ltS | eqz | wrap | extend =>
    simp only [stackStep] at h
    split at h
    · injection h with hb
      subst b
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      exact ⟨_,_,_,.number rfl,rfl,rfl⟩
    · contradiction

def context (d : Nat) : Labels := List.replicate d [] ++ [[i64]]
def result (d : Nat) : Types := if d = 0 then [i64] else []

theorem local_label {d x : Nat} (h : x < d) : (context d)[x]? = some [] := by
  simp [context,List.getElem?_append,h]

theorem typed_sound {ls a : Types} {d : Nat} {c : Code} (h : typed ls d a c = true) :
    InstrsOK pilot ls (context d) c a.reverse (result d) := by
  induction c generalizing d a with
  | stop =>
    simp [typed] at h
    simp [result, Nat.ne_of_gt h.1, h.2]
    exact .empty
  | block b k ib ik =>
    simp [typed] at h
    obtain ⟨⟨rfl,hb⟩,hk⟩ := h
    exact .block (ib hb) (ik hk)
  | loop b k ib ik =>
    simp [typed] at h
    obtain ⟨⟨rfl,hb⟩,hk⟩ := h
    exact .loop (ib hb) (ik hk)
  | cond t f k it if' ik =>
    simp [typed] at h
    obtain ⟨⟨⟨rfl,ht⟩,hf⟩,hk⟩ := h
    exact .cond (it ht) (if' hf) (ik hk)
  | op i k ik =>
    unfold typed at h
    split at h
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact .seq [] .ret .empty
    · simp at h
      obtain ⟨⟨hi,rfl⟩,rfl⟩ := h
      exact .seq [] (.br (local_label hi)) .empty
    · simp at h
      obtain ⟨⟨hi,rfl⟩,hk⟩ := h
      exact .seq [] (.brIf (local_label hi)) (ik hk)
    · split at h
      · rename_i t he
        obtain ⟨below,args,results,hi,ha,hb⟩ := stack_sound (context d) he
        have ih := ik h
        rw [ha]
        rw [hb] at ih
        exact .seq below hi ih
      · contradiction


/-- Module_ok (2.4) restricted to Shape. All type entries and imported
    signatures are closed numeric types, with no subtyping obligations.
    A single nullable funcref table defaults to null. The segment members
    are declared function references and therefore subtypes of funcref.
    Constant expressions are the literal i32 and ref.func forms. -/
def ExportOK (d : Shape) : External → Prop
  | .mem x | .global x => x = 0
  | .func x => x < d.imports.length + 1

structure DeclarationsOK (d : Shape) : Prop where
  imports : ∀ i ∈ d.imports, i.2.2 < d.types.length
  function : d.types[d.functionType]? = some entryType
  memory : d.pages ≤ 2^(32-16)
  table : d.minimum ≤ d.maximum ∧ d.maximum ≤ 2^32-1
  global : d.initial < 2^32
  active : d.table = 0 ∧ d.offset < 2^32
  refs : ∀ x ∈ d.functions, x < d.imports.length + 1
  defined : ∀ e ∈ d.exports, ExportOK d e.2
  distinct : (d.exports.map Prod.fst).Nodup

structure ModuleOK (d : Shape) (b : Body) : Prop where
  declarations : DeclarationsOK d
  function : InstrsOK d ([i64,i64] ++ b.locals) [[i64]] b.code [] [i64]

theorem declarations_ok : DeclarationsOK pilot := by
  constructor
  · decide +kernel
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro e h
    simp [pilot] at h
    rcases h with rfl | rfl | rfl <;> unfold ExportOK <;> decide +kernel
  · decide +kernel

theorem checked_typing {b : Body} (h : valid b = true) : ModuleOK pilot b :=
  ⟨declarations_ok,typed_sound (ls := entryType.args ++ b.locals) (a := []) (d := 0) h⟩

theorem checked_derivation {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true) :
    Module pilot (body s) inner.data.toList ∧ ModuleOK pilot (body s) ∧
    readModule inner.data.toList = some (body s) ∧
    functionAt pilot 8 = some ⟨[i64,i64],[i64]⟩ ∧
    functionAt pilot 0 = some ⟨[i32],[]⟩ ∧
    selection.data.toList = entry ∧ outer.size = 0 := by
  obtain ⟨hm,he,ho,_⟩ := accepted_module h
  obtain ⟨_,_,_,hd,_,hv⟩ := checked h
  exact ⟨hm,checked_typing hv,hd,rfl,rfl,he,ho⟩

end Functional.Wasm.Spec
