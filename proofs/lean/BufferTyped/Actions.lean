import BufferTyped.Symbolic
import BufferCore.Prefixes

namespace BufferTyped
open BufferCore

/-- Expression size supplies a cut hint. All operations on both sides of
    that cut are checked. Reads, writes and reservations must be last. -/
def Expr.cost : Expr → Nat
  | .var _ => 0
  | .lit _ => 1
  | .bin _ l r => l.cost + r.cost + 1

def Action.silent : Action → Nat
  | .write _ _ e => e.cost - 1
  | .load _ e | .alloc _ e => e.cost
  | .store p d => p.cost + d.cost

def destination : Op → Option Nat
  | .lit i _ | .copy i _ | .bin _ i .. => some i
  | _ => none

def bindPure (b : Bindings) (σ : Symbols) (x : Nat) (e : Expr) (op : Op) :
    Option Bindings := do
  let i ← destination op
  let τ ← scalar σ op
  if τ i = some e ∧ carries τ (without b x) = true then return replace b x i
  else none

def lastAction (b : Bindings) (σ : Symbols) : Action → Op → Option Bindings
  | .write _ x e, op => bindPure b σ x e op
  | .alloc x e,.alloc i j | .load x e,.load i j =>
    if σ j = some e ∧ preserves b x i σ = true then some (replace b x i) else none
  | .store p d,.store i j =>
    if σ i = some p ∧ σ j = some d ∧ carries σ b = true then some b else none
  | _,_ => none

inductive Paired (b : Bindings) : Machine → State → Prop where
  | live {v r} (c : Cursor) (k : Nat) (w : World) (h : Represents v r b) :
      Paired b ⟨.live c,v,w⟩ ⟨.live k,r,w⟩
  | fault (v r w) : Paired b ⟨.fault,v,w⟩ ⟨.invalid,r,w⟩
  | space (v r w) : Paired b ⟨.noSpace,v,w⟩ ⟨.noSpace,r,w⟩

theorem pure_sound {v r σ b x e op d} (m : Models v r σ)
    (ok : bindPure b σ x e op = some d) (c k w mode) :
    Paired d (perform ⟨.live c,v,w⟩ (.write mode x e)) (exec ⟨.live k,r,w⟩ op) := by
  unfold bindPure at ok
  cases dest : destination op <;> simp [dest] at ok
  cases sc : scalar σ op <;> simp [sc] at ok
  rename_i i τ
  obtain ⟨eq,target⟩ := ok
  subst d
  obtain ⟨r',he,models⟩ := scalar_sound m sc w k
  rw [he]
  exact .live _ _ _ (rebind (kept models eq.2) (models eq.1))

theorem last_sound {v r σ b a op d} (m : Models v r σ)
    (ok : lastAction b σ a op = some d) (c k w) :
    Paired d (perform ⟨.live c,v,w⟩ a) (exec ⟨.live k,r,w⟩ op) := by
  cases a with
  | write mode x e => exact pure_sound m ok c k w mode
  | alloc x e =>
    cases op <;> simp [lastAction] at ok
    obtain ⟨⟨eq,good⟩,rfl⟩ := ok
    simp only [perform,exec,m eq]
    cases w.heap.reserve (e.eval v).toNat with
    | none => exact .space ..
    | some h => exact .live _ _ _ (bind_result m good _)
  | load x e =>
    cases op <;> simp [lastAction] at ok
    obtain ⟨⟨eq,good⟩,rfl⟩ := ok
    simp only [perform,exec,m eq]
    cases w.heap.read (e.eval v).toNat with
    | none => exact .fault ..
    | some u => exact .live _ _ _ (bind_result m good _)
  | store p e =>
    cases op <;> simp [lastAction] at ok
    obtain ⟨⟨ptr,val,good⟩,rfl⟩ := ok
    simp only [perform,exec,m ptr,m val]
    split
    · exact .live _ _ _ (kept m good)
    · exact .fault ..

def matchAction (b : Bindings) (a : Action) (ops : List Op) : Option Bindings := do
  let σ ← (ops.take a.silent).foldlM scalar (symbols b)
  let op ← ops[a.silent]?
  lastAction b σ a op

theorem action_sound {b u s a ops d} (rel : Paired b u s)
    (ok : matchAction b a ops = some d) :
    Paired d (perform u a) ((ops.take (a.silent+1)).foldl exec s) := by
  cases rel with
  | fault =>
    rw [after_failure (.inl rfl)]
    exact .fault ..
  | space =>
    rw [after_failure (.inr rfl)]
    exact .space ..
  | @live v r c k w live =>
    cases sc : (ops.take a.silent).foldlM scalar (symbols b) <;>
      simp only [matchAction,sc,Option.bind_eq_bind,Option.bind] at ok
    · contradiction
    cases find : ops[a.silent]? <;> simp [find] at ok
    obtain ⟨r',he,models⟩ := scalars_sound (seeded live) sc w k
    rw [List.take_add_one,List.foldl_append,he,find]
    exact last_sound models ok c k w

end BufferTyped
