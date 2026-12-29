import Functional.Wasm.Catalogue

/- The pure tools have one inner guest function. The seven inert imports
   still occupy addresses. Check the actual instruction and reference
   spaces, including every continuation, independently of effect rows.
   This module has no premise about the V9 capability derivation. -/
namespace Functional.Wasm.Security

open Spec Spec.Context Spec.Instantiation

/-- Literal policy v1. No wildcard for future instruction constructors. -/
def allowed : Inst → Bool
  | .get _ | .set _ | .const32 _ | .const64 _ | .add | .mul | .ltS
  | .eq | .eqz | .wrap | .extend | .load8 | .br _ | .brIf _ | .ret => true
  | .call x => x == 0

def closedCode : Code → Bool
  | .stop => true
  | .op i k => allowed i && closedCode k
  | .block b k | .loop b k => closedCode b && closedCode k
  | .cond t e k => closedCode t && closedCode e && closedCode k

/-- These are declarations. Only the first operation can be invoked. -/
def interfaceV1 : Host :=
  [("sigil","fuel_decrement",[.i32],[]),
   ("sigil","send",[.i32,.i32,.i32,.i32],[]),
   ("sigil","ask",[.i32,.i32,.i32,.i32,.i64],[.i64]),
   ("sigil","spawn",[.i32,.i32,.i32,.i32,.i32],[.i32]),
   ("sigil","alloc",[.i32],[.i32]),
   ("sigil","cap_restrict",[.i32,.i32],[.i32]),
   ("sigil","cap_split",[.i32,.i64],[.i32]),
   ("sigil","cap_mint",[],[.i32])]

def linkedFuel (w : World) : Prop :=
  w.funcs[0]? = some ⟨fuelType,.host "sigil" "fuel_decrement"⟩

theorem binding (fn : Body) (xs : Array UInt8) :
    linkedFuel (staged fn xs) ∧ owner.funcs[0]? = some 0 ∧
    Linking.expand fuelType = some ⟨[.i32],[]⟩ := ⟨rfl,rfl,rfl⟩

theorem closed_subject (s : Subject) : closedCode (body s).code = true := by
  cases s with
  | echo => rfl
  | line l => cases l <;> rfl

def Confined : Term → Prop
  | .plain _ c | .trap _ c => closedCode c = true
  | .label l t => closedCode l.after = true ∧ closedCode l.resume = true ∧ Confined t
  | .reference a dt _ k => a = 0 ∧ dt = fuelType ∧ closedCode k = true

def IsInner (m : Machine) : Prop :=
  match m.phase with
  | .frame _ t => Confined t
  | .done _ => True
  | .invalid => False

theorem pack_closed {c : Code} (h : closedCode c = true) (vs : Stack) :
    Confined (Context.pack vs c) := by
  induction c generalizing vs with
  | op i k ih =>
    have hk := (Bool.and_eq_true_iff.mp h).2
    cases i <;> first | exact h | exact ih hk _
  | _ => exact h

theorem tail_closed {c k : Code} (h : closedCode (Context.append c k) = true) :
    closedCode k = true := by
  induction c with
  | stop => exact h
  | _ =>
    simp only [Context.append,closedCode,Bool.and_eq_true] at h
    rename_i ih
    exact ih h.2

theorem atom_closed {w i k vs ls f tr t ls' f' tr'}
    (link : linkedFuel w) (hi : allowed i = true) (hk : closedCode k = true)
    (step : Context.atom w i k vs ls f tr = .step t ls' f' tr') : Confined t := by
  unfold Context.atom at step
  dsimp only at step
  split at step
  all_goals try contradiction
  all_goals try (cases step; exact pack_closed hk _)
  all_goals try (split at step <;> first | contradiction | (cases step; exact pack_closed hk _))
  · simp [allowed] at hi
    unfold linkedFuel at link
    unfold direct at step
    rw [hi,show owner.funcs[0]? = some 0 by rfl] at step
    simp only [link] at step
    cases step
    exact ⟨rfl,rfl,hk⟩
  · cases step
    apply pack_closed
    split <;> exact hk

theorem host_closed {w a dt k vs ls f tr t ls' f' tr'}
    (link : linkedFuel w) (safe : Confined (.reference a dt vs k))
    (step : response w a vs k ls f tr = .step t ls' f' tr') : Confined t := by
  obtain ⟨rfl,rfl,hk⟩ := safe
  unfold linkedFuel at link
  rw [response,link] at step
  cases vs with
  | nil => contradiction
  | cons v vs =>
    cases v with
    | i64 => contradiction
    | i32 x =>
      simp only [show Linking.expand fuelType = some ⟨[.i32],[]⟩ by rfl] at step
      split at step
      · cases f with
        | zero => cases step; exact hk
        | succ => cases step; exact pack_closed hk _
      · contradiction

theorem preserves {w t ls f tr u ls' f' tr'} (link : linkedFuel w)
    (d : Derives w t ls f tr u ls' f' tr') (h : Confined t) : Confined u := by
  induction d with
  | instruction step =>
    simp only [Confined,closedCode,Bool.and_eq_true] at h
    exact atom_closed link h.1 h.2 step
  | host step => exact host_closed link h step
  | block | loop =>
    simp only [Confined,closedCode,Bool.and_eq_true] at h
    exact ⟨h.2,by simp [Scope.resume,closedCode,h],pack_closed h.1 _⟩
  | cond =>
    simp only [Confined,closedCode,Bool.and_eq_true] at h
    simp only [Confined,closedCode,Bool.and_eq_true]
    split <;> simp [h]
  | descend _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩
  | values => exact pack_closed h.1 _
  | branch _ => exact pack_closed h.2.1 _
  | escape | returning | trapLabel => exact h.1
  | trapInstrs _ => exact tail_closed h

theorem inner_step {w m q} (link : linkedFuel w) (d : FrameRule w m q)
    (h : IsInner m) : IsInner q := by
  cases d with
  | descend p => exact preserves link p h
  | _ => trivial

theorem inner_execution {s xs b path n} (p : RunsByRules s xs b path n)
    (i : Nat) (hi : i ≤ n) : IsInner (path i) := by
  induction i with
  | zero =>
    rw [p.1]
    exact ⟨rfl,rfl,pack_closed (closed_subject s) _⟩
  | succ i ih =>
    exact inner_step (binding _ _).1 (p.2 i hi) (ih (by omega))

/-- The events field alone does not contain a pending call or a load
    immediately before its read. Recover both from the active code. -/
inductive Command where
  | internal
  | load (address : Nat)
  | lookup (index : Nat) (args : Stack)
  | invoke (address : Nat) (args : Stack)
  | malformed
  | stopped
deriving DecidableEq, Repr

def command : Term → Command
  | .label _ t => command t
  | .plain vs (.op (.call x) _) => .lookup x vs
  | .plain (.i32 a :: _) (.op .load8 _) => .load a.toNat
  | .plain _ (.op .load8 _) => .malformed
  | .reference a _ vs _ => .invoke a vs
  | .plain _ _ | .trap _ _ => .internal

def current (m : Machine) : Command :=
  match m.phase with
  | .frame _ t => command t
  | .done _ => .stopped
  | .invalid => .malformed

/-- Events are newest first. Each effect is justified by the instruction
    at the source of the edge. A lookup only creates a pending reference. -/
def Effect (c : Command) (f : Nat) (tr : List Event)
    (u : Term) (f' : Nat) (tr' : List Event) : Prop :=
  match c with
  | .internal => f' = f ∧ tr' = tr
  | .load a => f' = f ∧ ∃ v, tr' = .read a v :: tr
  | .lookup x vs =>
    x = 0 ∧ command u = .invoke 0 vs ∧ f' = f ∧ tr' = tr
  | .invoke a vs =>
    a = 0 ∧ (∃ tail, vs = .i32 1 :: tail) ∧
    match f with
    | 0 => f' = 0 ∧ tr' = tr ∧ (signals u).1 = true
    | n+1 => f' = n ∧ tr' = .debit :: tr ∧ (signals u).1 = false
  | .malformed | .stopped => False

theorem atom_effect {w i k vs ls f tr t ls' f' tr'}
    (link : linkedFuel w) (hi : allowed i = true)
    (step : Context.atom w i k vs ls f tr = .step t ls' f' tr') :
    Effect (command (.plain vs (.op i k))) f tr t f' tr' := by
  unfold Context.atom at step
  dsimp only at step
  split at step
  all_goals try contradiction
  all_goals try (cases step; exact ⟨rfl,rfl⟩)
  all_goals try (split at step <;> first | contradiction | (cases step; exact ⟨rfl,rfl⟩))
  · split at step
    · cases step
      exact ⟨rfl,_,rfl⟩
    · contradiction
  · simp [allowed] at hi
    unfold linkedFuel at link
    unfold direct at step
    rw [hi,show owner.funcs[0]? = some 0 by rfl] at step
    simp only [link] at step
    cases step
    exact ⟨hi,rfl,rfl,rfl⟩

theorem host_effect {w a dt k vs ls f tr t ls' f' tr'}
    (link : linkedFuel w) (safe : Confined (.reference a dt vs k))
    (step : response w a vs k ls f tr = .step t ls' f' tr') :
    Effect (.invoke a vs) f tr t f' tr' := by
  obtain ⟨rfl,rfl,_⟩ := safe
  unfold linkedFuel at link
  rw [response,link] at step
  cases vs with
  | nil => contradiction
  | cons v vs =>
    cases v with
    | i64 => contradiction
    | i32 x =>
      simp only [show Linking.expand fuelType = some ⟨[.i32],[]⟩ by rfl] at step
      split at step
      · rename_i eq
        subst x
        refine ⟨rfl,⟨vs,rfl⟩,?_⟩
        cases f with
        | zero => cases step; exact ⟨rfl,rfl,rfl⟩
        | succ => cases step; exact ⟨rfl,rfl,by rw [signals_pack]⟩
      · contradiction

theorem local_effect {w t ls f tr u ls' f' tr'} (link : linkedFuel w)
    (d : Derives w t ls f tr u ls' f' tr') (h : Confined t) :
    Effect (command t) f tr u f' tr' := by
  induction d with
  | instruction step =>
    simp only [Confined,closedCode,Bool.and_eq_true] at h
    exact atom_effect link h.1 step
  | host step => exact host_effect link h step
  | @descend l t _ _ _ u _ _ _ _ ih =>
    have e := ih h.2.2
    rw [command]
    unfold Effect at *
    simp only [command,signals]
    exact e
  | _ => exact ⟨rfl,rfl⟩

def Boundary (m q : Machine) : Prop :=
  match q.phase with
  | .frame _ t => Effect (current m) m.credit m.events t q.credit q.events
  | .done (.returned v) => current m = .internal ∧ q.credit = m.credit ∧
      q.events = .returned v :: m.events
  | .done .exhausted => current m = .internal ∧ q.credit = 0 ∧ m.credit = 0 ∧
      q.events = m.events ∧ (readout m).1.refused = true
  | .done .trap | .done (.forbidden _) | .invalid => False

theorem boundary {w m q} (link : linkedFuel w) (h : IsInner m)
    (d : FrameRule w m q) (refusal : (readout m).1.refused = true → m.credit = 0) :
    Boundary m q := by
  cases d with
  | descend p => exact local_effect link p h
  | returning | values => exact ⟨rfl,rfl,rfl⟩
  | trap => exact ⟨rfl,refusal rfl,refusal rfl,rfl,rfl⟩

end Functional.Wasm.Security
