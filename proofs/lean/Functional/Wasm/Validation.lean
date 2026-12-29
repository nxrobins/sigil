import Functional.Wasm.Typing
import Functional.Wasm.Unique

/- Validation of a function in the numeric fragment. Reconstruct the
   stack, local-initialization and label judgments on syntax lists with
   explicit single-instruction, framing, composition and subtyping rules.
   This layer never invokes the executable checker. -/
namespace Functional.Wasm.Spec.Validation

open Kind

inductive LocalType where
  | initialized (t : Kind)
  | uninitialized (t : Kind)

def LocalType.kind : LocalType → Kind
  | .initialized t | .uninitialized t => t

abbrev Locals := List LocalType

/-- Only numeric types occur. Each is valid and a subtype of itself.
    Every local index in an instruction type must be in scope. -/
def InScope (ls : Locals) (j : Judgement) : Prop :=
  ∀ x ∈ j.writes, ∃ l, ls[x]? = some l

/-- The two sequence helpers used by Instrtype_sub. A retained index
    remains in its original position, including repeated occurrences. -/
def exclude (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x = y then [] else exclude x ys

def difference : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys => exclude x ys ++ difference xs ys

theorem exclude_mem {x y : Nat} {ys : List Nat} :
    y ∈ exclude x ys ↔ y = x ∧ x ∉ ys := by
  induction ys with
  | nil => simp [exclude]
  | cons z zs ih =>
    by_cases eq : x = z <;> simp [exclude,eq,ih]

theorem difference_mem {x : Nat} {xs ys : List Nat} :
    x ∈ difference xs ys ↔ x ∈ xs ∧ x ∉ ys := by
  induction xs with
  | nil => simp [difference]
  | cons y ys ih =>
    simp only [difference,List.mem_append,exclude_mem,ih,List.mem_cons,or_and_right]
    by_cases eq : x = y <;> simp [eq]

/-- Numeric specialization of Instrtype_sub. The extra obligations
    concern effects promised by the new type but absent from the old.
    The only instance used here has no new effects. -/
structure Sub (ls : Locals) (u v : Judgement) : Prop where
  input : v.before = u.before
  output : u.after = v.after
  already : ∀ x ∈ difference v.writes u.writes, ∃ t, ls[x]? = some (.initialized t)

inductive Term where
  | atom (i : Inst)
  | block (body : List Term)
  | loop (body : List Term)
  | cond (yes no : List Term)

def terms : Code → List Term
  | .stop => []
  | .op i k => .atom i :: terms k
  | .block b k => .block (terms b) :: terms k
  | .loop b k => .loop (terms b) :: terms k
  | .cond y n k => .cond (terms y) (terms n) :: terms k

/-- Shape has a single memory32. The only packed load is i32.load8_u
    at memory zero, alignment exponent zero, static offset zero. -/
inductive Single (d : Shape) (ls : Locals) (labels : Labels) (returns : Types) :
    Inst → Judgement → Prop where
  | numeric {i a b} : scalar i = some (a,b) → Single d ls labels returns i ⟨a,[],b⟩
  | read {x t} : ls[x]? = some (.initialized t) → Single d ls labels returns (.get x) (get t)
  | write {x l} : ls[x]? = some l → Single d ls labels returns (.set x) (assign x l.kind)
  | direct {x t} : functionAt d x = some t →
      Single d ls labels returns (.call x) (call t.args t.results)
  | packed : memarg 0 0 8 Equation.size32 →
      Single d ls labels returns .load8 (load i32 i32)
  | unconditional {x ts out} : labels[x]? = some ts →
      Single d ls labels returns (.br x) (jump [] out ts)
  | conditional {x ts} : labels[x]? = some ts →
      Single d ls labels returns (.brIf x) (branch ts)
  | exit {out} : Single d ls labels returns .ret (ret [] out returns)

/-- Restrict sequencing to an empty left effect, so with_locals is
    the identity. The sub rule below supplies this case for local.set.
    All structured instructions have an empty block signature. -/
inductive Sequence (d : Shape) (ls : Locals) (returns : Types) :
    Labels → List Term → Judgement → Prop where
  | empty {labels} : Sequence d ls returns labels [] ⟨[],[],[]⟩
  | one {labels i j} : Single d ls labels returns i j → InScope ls j →
      Sequence d ls returns labels [.atom i] j
  | seq {labels p q a b w c} :
      Sequence d ls returns labels p ⟨a,[],b⟩ →
      Sequence d ls returns labels q ⟨b,w,c⟩ →
      Sequence d ls returns labels (p ++ q) ⟨a,w,c⟩
  | sub {labels p u v} : Sequence d ls returns labels p u →
      Sub ls u v → InScope ls v → Sequence d ls returns labels p v
  | frame {labels p a w b} (ts : Types) :
      Sequence d ls returns labels p ⟨a,w,b⟩ →
      Sequence d ls returns labels p ⟨ts ++ a,w,ts ++ b⟩
  | enterBlock {labels body} :
      Sequence d ls returns (blockLabel [] [] :: labels) body ⟨[],[],[]⟩ →
      Sequence d ls returns labels [.block body] (block [] [])
  | enterLoop {labels body} :
      Sequence d ls returns (loopLabel [] [] :: labels) body ⟨[],[],[]⟩ →
      Sequence d ls returns labels [.loop body] (loop [] [])
  | split {labels y n} :
      Sequence d ls returns (condLabel_1 [] [] :: labels) y ⟨[],[],[]⟩ →
      Sequence d ls returns (condLabel_2 [] [] :: labels) n ⟨[],[],[]⟩ →
      Sequence d ls returns labels [.cond y n] (cond [] [])

def updates : Inst → List Nat
  | .set x => [x]
  | _ => []

theorem initialized_at {ls : Types} {x : Nat} {t : Kind} (h : ls[x]? = some t) :
    (ls.map LocalType.initialized)[x]? = some (.initialized t) := by
  simp [List.getElem?_map,h]

theorem single_rule {d ls labels i a b} (h : InstrOK d ls labels i a b) :
    Single d (ls.map LocalType.initialized) labels [i64] i ⟨a,updates i,b⟩ ∧
    InScope (ls.map LocalType.initialized) ⟨a,updates i,b⟩ := by
  cases h with
  | number hi =>
    have empty : updates i = [] := by cases i <;> first | rfl | contradiction
    rw [empty]
    exact ⟨.numeric hi,by simp [InScope]⟩
  | get hi => exact ⟨.read (initialized_at hi),by simp [InScope,updates]⟩
  | set hi =>
    refine ⟨.write (initialized_at hi),?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,initialized_at hi⟩
  | call hi => exact ⟨.direct hi,by simp [InScope,updates]⟩
  | load hm => exact ⟨.packed hm,by simp [InScope,updates]⟩
  | br hi => exact ⟨.unconditional hi,by simp [InScope,updates]⟩
  | brIf hi => exact ⟨.conditional hi,by simp [InScope,updates]⟩
  | ret => exact ⟨.exit,by simp [InScope,updates]⟩

theorem forget_writes {d ls retTy labels p a w b}
    (h : Sequence d ls retTy labels p ⟨a,w,b⟩) :
    Sequence d ls retTy labels p ⟨a,[],b⟩ :=
  .sub h ⟨rfl,rfl,by simp [difference_mem]⟩ (by simp [InScope])

theorem sequence_rule {d ls labels c a b} (h : InstrsOK d ls labels c a b) :
    Sequence d (ls.map LocalType.initialized) [i64] labels (terms c) ⟨a,[],b⟩ := by
  induction h with
  | @empty labels stack =>
    simpa [terms] using (Sequence.frame (d := d) (ls := ls.map LocalType.initialized)
      (returns := [i64]) (labels := labels) stack .empty)
  | seq below op _ next =>
    obtain ⟨one,scope⟩ := single_rule op
    exact .seq (.frame below (forget_writes (.one one scope))) next
  | block _ _ body next => exact .seq (.enterBlock body) next
  | loop _ _ body next => exact .seq (.enterLoop body) next
  | cond _ _ _ y n next => exact .seq (.split y n) next

def bits : Kind → Nat
  | .i32 => Equation.size32
  | .i64 => Equation.size64

def ready (ls : Types) := ls.map LocalType.initialized

/-- The local default is an in-range integer constant. Parameter values
    are supplied by the caller and are marked SET independently. -/
theorem defaultable (t : Kind) : defaultInt < 2^(bits t) := by
  cases t <;> decide

structure Validated (d : Shape) (b : Body) : Prop where
  signature : d.types[d.functionType]? = some entryType
  memory : d.pages ≤ 2^(Equation.size32-pageBits)
  table : d.minimum ≤ d.maximum ∧ d.maximum ≤ 2^Equation.size32-reserved
  locals : ∀ t ∈ b.locals, defaultInt < 2^(bits t)
  expression : Sequence d (ready entryType.args ++ ready b.locals) entryType.results
    [entryType.results] (terms b.code) ⟨[],[],entryType.results⟩

theorem validate_function {d b} (h : ModuleOK d b) : Validated d b := by
  refine ⟨h.declarations.function,h.declarations.memory,h.declarations.table,
    fun t _ => defaultable t,?_⟩
  have hs := sequence_rule h.function
  rw [List.map_append] at hs
  exact hs

/-- Uniform over alternative derivations, even if the client knows only
    that the inner bytes were accepted and parsed by the pilot grammar. -/
theorem all_derivations {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    {d b} (p : Module d b inner.data.toList) : Validated d b := by
  obtain ⟨original,ok,_⟩ := checked_derivation h
  obtain ⟨rfl,rfl⟩ := module_unique p original
  exact validate_function ok

end Functional.Wasm.Spec.Validation
