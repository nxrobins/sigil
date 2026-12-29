import TypedCore.Arithmetic
import TypedCore.Link
import Functional.Wasm.Relational

/- Compose the typed proofs with the existing, more restrictive modeled
   launch. The typed result is advisory. No grants or admission state. -/
namespace TypedCore.Loop
open Functional Pilot Wasm.Schedule

def expression : Term → Expr
  | .ptr => .ptr
  | .len => .len
  | .lit w => .lit w
  | .add l r => .plus (expression l) (expression r)
  | .mul l r => .times (expression l) (expression r)

theorem expression_value (t : Term) (xs : Array UInt8) (v : Locals) :
    (expression t).eval xs v = some (t.eval (word base) (word xs.size)) := by
  induction t <;> simp_all [expression,Term.eval,Expr.eval]

def program : Wasm.Subject → Block
  | .echo => .ret (expression echoTerm)
  | .line l => tool l

def ticks : Wasm.Subject → Array UInt8 → Nat
  | .echo, _ => 1
  | .line _, xs => bound xs

def Image.sections (m : Image) : Wasm.Catalogue.Sections :=
  ⟨m.a0,m.a1,m.a2,m.selection,m.inner,m.outer⟩

def matchesImage (s : Wasm.Subject) (m : Image) : Bool :=
  match s with
  | .echo => decide (TypedCore.check m.typed m.desugared m.a0 = some (echoTerm,echo)) &&
      Wasm.check .echo m.a0 m.a1 m.a2 m.selection m.inner m.outer
  | .line l => accepts l m

theorem target_check {s m} (h : matchesImage s m = true) :
    Wasm.check s m.a0 m.a1 m.a2 m.selection m.inner m.outer = true := by
  cases s <;> exact (Bool.and_eq_true_iff.mp h).2

theorem echo_return (xs : Array UInt8) (b n : Nat) (hn : 1 ≤ n) :
    execute (program .echo) xs b n =
      ⟨.done (packed xs.size),{},b,[.returned (packed xs.size)]⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    rw [execute, Nat.add_comm, compose]
    have h : walk xs 1 (initialState (program .echo) b) =
        ⟨.done (packed xs.size),{},b,[.returned (packed xs.size)]⟩ := by
      simp only [walk,tick,initialState,program,statement,expression_value]
      rfl
    rw [h,stable xs (by rfl)]

/-- A live or faulted statement machine has no return or refusal. -/
def outcome (m : Machine) : Option Wasm.Config :=
  match m.control with
  | .done w => some ⟨.halt (.returned w),m.fuel,m.trace⟩
  | .exhausted => some ⟨.halt .exhausted,m.fuel,m.trace⟩
  | _ => none

theorem terminal (s : Wasm.Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b n : Nat) (hn : ticks s xs ≤ n) :
    outcome (execute (program s) xs b n) = some (Wasm.expected s xs b) := by
  cases s with
  | echo => rw [echo_return xs b n hn]; rfl
  | line l =>
    obtain ⟨v,e⟩ := finishes l xs hx b n hn
    rw [program,e,final,Wasm.expected,Wasm.answer]
    split <;> rfl

theorem endpoints (s : Wasm.Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    typedHistory (program s) xs b (ticks s xs) = airHistory s xs b (Wasm.nAir xs) := by
  cases s with
  | echo =>
    unfold typedHistory airHistory
    rw [ticks,echo_return xs b _ (Nat.le_refl _),
      observed (Wasm.air_result .echo xs hx b _ (Nat.le_refl _))]
    rfl
  | line l => exact same_end l xs hx b _ (Nat.le_refl _)

theorem typed_safe (s : Wasm.Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat) :
    let t := execute (program s) xs b n
    t.control ≠ .fault ∧ recorded ⟨xs⟩ t.trace ∧ t.fuel + debits t.trace = b := by
  cases s with
  | echo =>
    cases n with
    | zero => exact ⟨by intro h; contradiction, trivial, rfl⟩
    | succ n =>
      rw [echo_return xs b _ (by omega)]
      exact ⟨by simp, trivial, rfl⟩
  | line l => exact ⟨no_fault l xs hx b n,accounted l xs hx b n⟩


open Wasm.Security

def spelling : Wasm.Subject → Wire
  | .echo => header ++ echoTerm.encode
  | .line l => wire (tool l)

theorem identity {s m} (h : matchesImage s m = true) :
    m.typed = spelling s ∧ m.desugared = m.typed := by
  cases s with
  | echo =>
    have ok : TypedCore.check m.typed m.desugared m.a0 = some (echoTerm,echo) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    obtain ⟨t,d,_⟩ := TypedCore.checked ok
    exact ⟨(canonical t).2,d⟩
  | line l => exact (sound (l := l) (m := m) h).typed.2.2

/-- A caller cannot select two distinct typed images for one lower tuple. -/
theorem unique {s t m p} (a : matchesImage s m = true) (b : matchesImage t p = true)
    (eq : m.sections = p.sections) :
    s = t ∧ m.typed = p.typed ∧ m.desugared = p.desugared := by
  have left := (model_security (s := s) (w := m.sections) (target_check a)).launchable.1
  have right := (model_security (s := t) (w := p.sections) (target_check b)).launchable.1
  rw [eq] at left
  obtain rfl := chosen_subject left right
  have e := (identity a).1.trans (identity b).1.symm
  exact ⟨rfl,e,by rw [(identity a).2,(identity b).2,e]⟩

/-- The statement clock cannot bypass the model's selection, size or credit
    restrictions. An exhausted result is a modeled refusal, not success. -/
def Calls (s : Wasm.Subject) (m : Image) : Prop :=
  ∀ req xs b out meter, candidate s m.sections req xs b = some (out,meter) ↔
    Wasm.select req m.inner = some (Wasm.body s) ∧ xs.size ≤ 4096 ∧ b < 2^64 ∧
    outcome (execute (program s) xs b (ticks s xs)) = some out ∧
    meter = meterAt s xs b (Wasm.nWasm xs)

theorem calls {s m} (secure : ModelSecurity s m.sections) : Calls s m := by
  intro req xs b out meter
  constructor
  · intro actual
    obtain ⟨_,sel,hx,hb,_⟩ := Wasm.invoked actual
    obtain ⟨_,result,charge,_⟩ := secure.result _ _ _ _ _ actual
    exact ⟨sel,hx,hb,by rw [result]; exact terminal s xs hx b _ (Nat.le_refl _),charge⟩
  · rintro ⟨sel,hx,hb,result,rfl⟩
    rw [terminal s xs hx b _ (Nat.le_refl _)] at result
    cases result
    exact (secure.selected req sel xs hx b hb).1

structure Secured (s : Wasm.Subject) (m : Image) : Prop where
  exactBytes : m.typed = spelling s ∧ m.desugared = m.typed
  translation : match s with
    | .echo => TypedCore.check m.typed m.desugared m.a0 = some (echoTerm,echo)
    | .line l => Certified l m
  model : ModelSecurity s m.sections
  invocation : Calls s m
  correspondence : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b, b < 2^64 →
    Wasm.Spec.Corresponds s m.a0 m.a1 m.a2 m.selection m.inner m.outer xs b
  typed : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b,
    (∀ n, let t := execute (program s) xs b n
          t.control ≠ .fault ∧ recorded ⟨xs⟩ t.trace ∧ t.fuel + debits t.trace = b) ∧
    (∀ n, ticks s xs ≤ n →
      outcome (execute (program s) xs b n) = some (Wasm.expected s xs b)) ∧
    Ordered (program s) s xs b (ticks s xs) ∧ EveryPrefix (program s) s xs b (ticks s xs)

theorem secured {s m} (h : matchesImage s m = true) : Secured s m := by
  have hw := target_check h
  have security := model_security (s := s) (w := m.sections) hw
  refine ⟨identity h,?_,security,calls security,Wasm.Spec.checked_semantics hw,?_⟩
  · cases s with
    | echo => exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    | line l => exact sound (l := l) (m := m) h
  · intro xs hx b
    have hk : ticks s xs ≤ bound xs := by cases s <;> simp only [ticks,bound] <;> omega
    have eq := endpoints s xs hx b
    exact ⟨typed_safe s xs hx b,terminal s xs hx b,ordered hx hk eq,every hx eq⟩

end TypedCore.Loop
