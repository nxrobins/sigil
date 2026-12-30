import Functional.Wasm.Context

namespace Functional.Wasm.Spec.Context
open Instantiation

/-- Only local labels are branch targets. The one-result function
    label is added after all zero-arity labels, on the outside. -/
structure Local where
  restart : Option Code
  after : Code

def Local.scope (l : Local) : Scope := ⟨0,l.restart,l.after⟩
def Local.label (l : Local) : Label := ⟨l.after,l.scope.resume⟩

def scopes (path : List Local) := path.map Local.scope ++ [outer]

def nest : List Scope → Term → Term
  | [], t => t
  | l :: rest, t => nest rest (.label l t)

def inside (p : List Scope) (t : Term) (ls : Stack) (f : Nat) (tr : List Event) : Machine :=
  ⟨.frame ls (nest p t),f,tr⟩

def fuelType := Linking.roll ⟨[.i32],[]⟩

/-- Keep all suffixes and the original frame during unwinding.
    Trap contexts still awaiting cleanup are related to the same
    focused state as their cleaned versions. -/
inductive Related : Redex → Machine → Prop where
  | live (p : List Local) (c : Code) (ls vs : Stack) (f : Nat) (tr : List Event) :
    Related ⟨.region c (p.map Local.label) ls vs,f,tr⟩
      (inside (scopes p) (pack vs c) ls f tr)
  | pending (p : List Local) (k : Code) (ls tail : Stack) (f : Nat) (tr : List Event) :
    Related ⟨.invokeHost 0 k (p.map Local.label) ls (.i32 1 :: tail),f,tr⟩
      (inside (scopes p) (.reference 0 fuelType (.i32 1 :: tail) k) ls f tr)
  | returning (p : List Scope) (k : Code) (ls : Stack) (v : Word) (f : Nat) (tr : List Event) :
    Related ⟨.escape (some v) p.length,f,tr⟩
      (inside p (.plain [.i64 v] (.op .ret k)) ls f tr)
  | refused (p : List Scope) (k : Code) (ls vs : Stack) (f : Nat) (tr : List Event) :
    Related ⟨.escape none p.length,f,tr⟩ (inside p (.trap vs k) ls f tr)
  | done (r : Result) (f : Nat) (tr : List Event) :
    Related ⟨.finished r,f,tr⟩ ⟨.done r,f,tr⟩

theorem arities (m n : Nat) : blockArity m n = n ∧ loopArity m n = m := by
  exact ⟨rfl,rfl⟩

theorem block_scope (b k : Code) :
    Scope.mk (blockArity 0 0) (blockContinuation b) k = (Local.mk none k).scope := by
  rw [(arities 0 0).1]
  rfl

theorem loop_scope (b k : Code) :
    Scope.mk (loopArity 0 0) (loopContinuation b) k = (Local.mk (some b) k).scope := by
  rw [(arities 0 0).2]
  rfl

theorem selected (a : BitVec 32) (t e : Code) :
    selectArm a t e = if a = 0 then e else t := by rfl

theorem branch_if (a : BitVec 32) : taken a = true ↔ a ≠ 0 := by
  simp [taken]

theorem depth (n : Nat) : outerDepth (n+1) = n := by simp [outerDepth]

theorem discard_iff (vs : Stack) (k : Code) :
    discard (!vs.isEmpty) (decide (k ≠ .stop)) = true ↔ vs ≠ [] ∨ k ≠ .stop := by
  cases vs <;> simp [discard]

theorem nested {s ls f tr t t' ls' f' tr'}
    (h : inspect s ls f tr t = .step t' ls' f' tr') (p : List Scope) :
    inspect s ls f tr (nest p t) = .step (nest p t') ls' f' tr' := by
  induction p generalizing t t' with
  | nil => exact h
  | cons l p ih =>
    apply ih (t := .label l t) (t' := .label l t')
    rw [inspect,h]
    rfl

theorem lifted {s ls f tr t t' ls' f' tr'}
    (h : inspect s ls f tr t = .step t' ls' f' tr') (p : List Scope) :
    tick s (inside p t ls f tr) = inside p t' ls' f' tr' := by
  unfold inside
  rw [tick,nested h]
  rfl

/-- Stuttering, one reduction, or a silent trap cleanup followed by
    one reduction. Even the extra state has to represent the source. -/
def Segment (s : World) (r q : Redex) (m : Machine) : Prop :=
  Related q m ∨ Related q (tick s m) ∨
    (Related r (tick s m) ∧ Related q (tick s (tick s m)))

def Legal (r : Redex) : Prop :=
  ∀ a k lbl ls vs, r.focus = .invokeHost a k lbl ls vs →
    a = 0 ∧ ∃ tail, vs = .i32 1 :: tail

theorem returning_step (s : World) (p : List Scope) (k : Code)
    (ls : Stack) (v : Word) (f : Nat) (tr : List Event) :
    Related (reduce (memory s) ⟨.escape (some v) p.length,f,tr⟩)
      (tick s (inside p (.plain [.i64 v] (.op .ret k)) ls f tr)) := by
  cases p with
  | nil => exact .done (.returned v) _ _
  | cons l p =>
    have h : inspect s ls f tr (.label l (.plain [.i64 v] (.op .ret k))) =
        .step (.plain [.i64 v] (.op .ret l.after)) ls f tr := rfl
    change Related _ (tick s (inside p (.label l (.plain [.i64 v] (.op .ret k))) ls f tr))
    rw [lifted h]
    exact .returning p l.after ls v f tr

theorem bare_trap (s : World) (p : List Scope)
    (ls : Stack) (f : Nat) (tr : List Event) :
    Related (reduce (memory s) ⟨.escape none p.length,f,tr⟩)
      (tick s (inside p (.trap [] .stop) ls f tr)) := by
  cases p with
  | nil => exact .done .exhausted _ _
  | cons l p =>
    have h : inspect s ls f tr (.label l (.trap [] .stop)) =
        .step (.trap [] l.after) ls f tr := rfl
    change Related _ (tick s (inside p (.label l (.trap [] .stop)) ls f tr))
    rw [lifted h]
    exact .refused p l.after ls [] f tr

theorem refused_step (s : World) (p : List Scope) (k : Code)
    (ls vs : Stack) (f : Nat) (tr : List Event) :
    Segment s ⟨.escape none p.length,f,tr⟩
      (reduce (memory s) ⟨.escape none p.length,f,tr⟩)
      (inside p (.trap vs k) ls f tr) := by
  by_cases h : vs ≠ [] ∨ k ≠ .stop
  · have drop : inspect s ls f tr (.trap vs k) = .step (.trap [] .stop) ls f tr := by
      rw [inspect,if_pos ((discard_iff vs k).mpr h)]
    refine .inr (.inr ?_)
    rw [lifted drop]
    exact ⟨.refused p .stop ls [] f tr,bare_trap s p ls f tr⟩
  · have eq : vs = [] ∧ k = .stop := by simpa using h
    rw [eq.1,eq.2]
    exact .inr (.inl (bare_trap s p ls f tr))

theorem local_step {s : World} {r : Redex} {t : Term} {p : List Local} {c : Code}
    {ls ls' vs' : Stack} {f f' : Nat} {tr tr' : List Event}
    (h : inspect s ls f tr t = .step (pack vs' c) ls' f' tr') :
    Segment s r ⟨.region c (p.map Local.label) ls' vs',f',tr'⟩
      (inside (scopes p) t ls f tr) := by
  refine .inr (.inl ?_)
  rw [lifted h]
  exact .live _ _ _ _ _ _

theorem branch_step (s : World) (d : Nat) (p : List Local) (k : Code)
    (ls : Stack) (f : Nat) (tr : List Event)
    (good : (operation (memory s) (.br d) k (p.map Local.label) ls [] f tr).focus ≠ .unsupported) :
    Related (operation (memory s) (.br d) k (p.map Local.label) ls [] f tr)
      (tick s (inside (scopes p) (pack [] (.op (.br d) k)) ls f tr)) := by
  cases p with
  | nil => cases d <;> exact False.elim (good rfl)
  | cons l p =>
    change Related _ (tick s (inside (scopes p)
      (.label l.scope (.plain [] (.op (.br d) k))) ls f tr))
    cases d with
    | zero =>
      have h : inspect s ls f tr (.label l.scope (.plain [] (.op (.br 0) k))) =
          .step (pack [] l.scope.resume) ls f tr := rfl
      rw [lifted h]
      exact .live p l.scope.resume ls [] f tr
    | succ n =>
      have h : inspect s ls f tr (.label l.scope (.plain [] (.op (.br (n+1)) k))) =
          .step (pack [] (.op (.br n) l.after)) ls f tr := by
        change Action.step (pack [] (.op (.br (outerDepth (n+1))) l.after)) ls f tr = _
        rw [depth]
      rw [lifted h]
      exact .live p (.op (.br n) l.after) ls [] f tr

theorem request_step (fn : Body) (xs : Array UInt8) (p : List Local)
    (k : Code) (ls tail : Stack) (f : Nat) (tr : List Event) :
    Related ⟨.invokeHost 0 k (p.map Local.label) ls (.i32 1 :: tail),f,tr⟩
      (tick (staged fn xs) (inside (scopes p)
        (pack (.i32 1 :: tail) (.op (.call 0) k)) ls f tr)) := by
  have h : inspect (staged fn xs) ls f tr (pack (.i32 1 :: tail) (.op (.call 0) k)) =
      .step (.reference 0 fuelType (.i32 1 :: tail) k) ls f tr := rfl
  rw [lifted h]
  exact .pending p k ls tail f tr

theorem answer_step (fn : Body) (xs : Array UInt8) (p : List Local)
    (k : Code) (ls tail : Stack) (f : Nat) (tr : List Event) :
    Related (reduce (placed xs) ⟨.invokeHost 0 k (p.map Local.label) ls (.i32 1 :: tail),f,tr⟩)
      (tick (staged fn xs) (inside (scopes p)
        (.reference 0 fuelType (.i32 1 :: tail) k) ls f tr)) := by
  cases f with
  | zero =>
    have h : inspect (staged fn xs) ls 0 tr (.reference 0 fuelType (.i32 1 :: tail) k) =
        .step (.trap tail k) ls 0 tr := rfl
    rw [lifted h]
    have eq : (p.map Local.label).length + 1 = (scopes p).length := by simp [scopes]
    change Related ⟨.escape none ((p.map Local.label).length + 1),0,tr⟩ _
    rw [eq]
    exact .refused _ _ _ _ _ _
  | succ n =>
    have h : inspect (staged fn xs) ls (n+1) tr (.reference 0 fuelType (.i32 1 :: tail) k) =
        .step (pack tail k) ls n (.debit :: tr) := rfl
    rw [lifted h]
    exact .live p k ls tail n (.debit :: tr)


theorem operation_step (fn : Body) (xs : Array UInt8) (p : List Local)
    (i : Inst) (k : Code) (ls vs : Stack) (f : Nat) (tr : List Event)
    (good : (operation (placed xs) i k (p.map Local.label) ls vs f tr).focus ≠ .unsupported)
    (bound : Legal (operation (placed xs) i k (p.map Local.label) ls vs f tr)) :
    Segment (staged fn xs) ⟨.region (.op i k) (p.map Local.label) ls vs,f,tr⟩
      (operation (placed xs) i k (p.map Local.label) ls vs f tr)
      (inside (scopes p) (pack vs (.op i k)) ls f tr) := by
  cases i with
  | const32 n => exact .inl (.live p k ls (.i32 (BitVec.ofNat 32 n) :: vs) f tr)
  | const64 n => exact .inl (.live p k ls (.i64 (BitVec.ofNat 64 n) :: vs) f tr)
  | ret =>
    cases vs with
    | nil => exact False.elim (good rfl)
    | cons a v =>
      cases a <;> cases v <;> try exact False.elim (good rfl)
      rename_i x
      have eq : (p.map Local.label).length + 1 = (scopes p).length := by simp [scopes]
      apply Or.inl
      change Related ⟨.escape (some x) ((p.map Local.label).length + 1),f,tr⟩ _
      rw [eq]
      exact .returning _ k ls x f tr
  | br d =>
    cases vs with
    | nil => exact .inr (.inl (branch_step _ d p k ls f tr good))
    | cons => exact False.elim (good rfl)
  | brIf d =>
    cases vs with
    | nil => exact False.elim (good rfl)
    | cons a v =>
      cases a <;> cases v <;> try exact False.elim (good rfl)
      rename_i x
      by_cases h : x = 0
      · simp only [operation,if_pos h]
        apply local_step
        simp only [pack,inspect,plain,atom,branch_if,h,ne_eq,not_true_eq_false,if_false]
      · simp only [operation,if_neg h]
        apply local_step
        simp only [pack,inspect,plain,atom,branch_if,if_pos h]
  | call x =>
    obtain ⟨rfl,t,rfl⟩ := bound x k (p.map Local.label) ls vs rfl
    exact .inr (.inl (request_step fn xs p k ls t f tr))
  | get x =>
    cases h : ls[x]? with
    | none =>
      simp only [operation,h] at good
      contradiction
    | some v =>
      simp only [operation,h]
      apply local_step
      simp only [pack,inspect,plain,atom,h]
  | set x =>
    cases vs with
    | nil => exact False.elim (good rfl)
    | cons a v =>
      by_cases h : x < ls.length
      · simp only [operation,if_pos h]
        apply local_step
        simp only [pack,inspect,plain,atom,if_pos h]
      · simp only [operation,if_neg h] at good
        contradiction
  | load8 =>
    cases vs with
    | nil => exact False.elim (good rfl)
    | cons a v =>
      cases a with
      | i64 => exact False.elim (good rfl)
      | i32 x =>
        cases h : Builtin.read8 (placed xs) x.toNat with
        | none =>
          simp only [operation,h] at good
          contradiction
        | some pair =>
          rcases pair with ⟨b,y⟩
          simp only [operation,h]
          apply local_step
          have eq : memory (staged fn xs) = placed xs := rfl
          simp only [pack,inspect,plain,atom,eq,h]
  | eqz | wrap | extend =>
    cases vs with
    | nil => exact False.elim (good rfl)
    | cons a v =>
      cases a <;> try exact False.elim (good rfl)
      simp only [operation]
      exact local_step rfl
  | add | mul | ltS | eq =>
    cases vs with
    | nil => exact False.elim (good rfl)
    | cons a v =>
      cases a <;> cases v <;> try exact False.elim (good rfl)
      rename_i _ w _
      cases w <;> try exact False.elim (good rfl)
      simp only [operation]
      exact local_step rfl


theorem region_step (fn : Body) (xs : Array UInt8) (p : List Local)
    (c : Code) (ls vs : Stack) (f : Nat) (tr : List Event)
    (good : (reduce (placed xs) ⟨.region c (p.map Local.label) ls vs,f,tr⟩).focus ≠ .unsupported)
    (bound : Legal (reduce (placed xs) ⟨.region c (p.map Local.label) ls vs,f,tr⟩)) :
    Segment (staged fn xs) ⟨.region c (p.map Local.label) ls vs,f,tr⟩
      (reduce (placed xs) ⟨.region c (p.map Local.label) ls vs,f,tr⟩)
      (inside (scopes p) (pack vs c) ls f tr) := by
  cases c with
  | op i k => exact operation_step fn xs p i k ls vs f tr good bound
  | stop =>
    cases p with
    | nil => exact False.elim (good rfl)
    | cons l p =>
      cases vs with
      | cons => exact False.elim (good rfl)
      | nil =>
        have h : inspect (staged fn xs) ls f tr (.label l.scope (.plain [] .stop)) =
            .step (pack [] l.after) ls f tr := rfl
        refine .inr (.inl ?_)
        change Related _ (tick _ (inside (scopes p) (.label l.scope (.plain [] .stop)) ls f tr))
        rw [lifted h]
        exact .live p l.after ls [] f tr
  | block b k =>
    cases vs with
    | cons => exact False.elim (good rfl)
    | nil =>
      let head : Local := ⟨none,k⟩
      have h : inspect (staged fn xs) ls f tr (pack [] (.block b k)) =
          .step (.label head.scope (pack [] b)) ls f tr := by
        simp only [pack,inspect,plain,block_scope]
        rfl
      refine .inr (.inl ?_)
      rw [lifted h]
      exact .live (head::p) b ls [] f tr
  | loop b k =>
    cases vs with
    | cons => exact False.elim (good rfl)
    | nil =>
      let head : Local := ⟨some b,k⟩
      have h : inspect (staged fn xs) ls f tr (pack [] (.loop b k)) =
          .step (.label head.scope (pack [] b)) ls f tr := by
        simp only [pack,inspect,plain,loop_scope]
        rfl
      refine .inr (.inl ?_)
      rw [lifted h]
      exact .live (head::p) b ls [] f tr
  | cond yes no k =>
    cases vs with
    | nil => exact False.elim (good rfl)
    | cons a v =>
      cases a <;> cases v <;> try exact False.elim (good rfl)
      simp only [reduce]
      apply local_step
      simp only [pack,inspect,plain,selected]

theorem simulate (fn : Body) (xs : Array UInt8) {r : Redex} {m : Machine}
    (rel : Related r m) (good : (reduce (placed xs) r).focus ≠ .unsupported)
    (bound : Legal (reduce (placed xs) r)) :
    Segment (staged fn xs) r (reduce (placed xs) r) m := by
  cases rel with
  | live p c ls vs f tr => exact region_step fn xs p c ls vs f tr good bound
  | pending p k ls tail f tr => exact .inr (.inl (answer_step fn xs p k ls tail f tr))
  | returning p k ls v f tr =>
    exact .inr (.inl (returning_step (staged fn xs) p k ls v f tr))
  | refused p k ls vs f tr => exact refused_step (staged fn xs) p k ls vs f tr
  | done => exact .inl (.done _ _ _)

theorem pilot_step (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b n : Nat) {m : Machine} (rel : Related (execute s xs b n) m) :
    Segment (staged (body s) xs) (execute s xs b n) (execute s xs b (n+1)) m := by
  have good := supported s xs hx b (n+1)
  have bound : Legal (execute s xs b (n+1)) := fun _ _ _ _ _ => host_only s xs hx b (n+1)
  have e : execute s xs b (n+1) = reduce (placed xs) (execute s xs b n) := by
    unfold execute
    rw [many_add]
    rfl
  rw [e] at good bound ⊢
  exact simulate _ _ rel good bound

end Functional.Wasm.Spec.Context
