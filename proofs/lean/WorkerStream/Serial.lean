import WorkerStream.Success

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable {p : Program} {d : Endpoint} {r : Binding.Record} {host : Bytes}
  {c : Call} {z : Digest} {u : Run} {bs : Bytes}

def view (d : Endpoint) (p : Program) (c : Call) (z : Digest) (u : Run) :=
  parent d (session d c p z u)

def outcome (d : Endpoint) (p : Program) (c : Call) (z : Digest) (u : Run) :=
  result d c (view d p c z u)

/-- For any nonce and segmentation, a successfully transferred call
    response decodes to this invocation of the same canonical capture.
    This does not presume a correct answer or a subsequent return. -/
theorem identifies (bound : Bound d r host) (terms : Terms d.frozen.policy (invocation c))
    (received : outcome d p c z u = .received bs) :
    ∃ ans, p.invoke (captured d r) c.input.toList c.budget [] = some ans ∧
      decode (tag d c (view d p c z u)) bs = some ans.val := by
  obtain ⟨out,child,rfl⟩ := transfer d c p z u bs ((transport_iff ..).mp received)
  obtain ⟨_,_,ans,run,response⟩ := actual (u := u) (p := p) (z := z) bound terms child
  exact ⟨ans,run,(decode_iff ..).mpr ⟨ans.property,response⟩⟩

/-- Public environmental coupling. Require equal failure class or
    two completed receives for an in-policy operation. No agreement
    about either payload or the success of either comparison. -/
inductive Sync (d : Endpoint) (p : Program) (c : Call)
    (z₁ z₂ : Digest) (u₁ u₂ : Run) : Prop where
  | failed : outcome d p c z₁ u₁ = .failed → outcome d p c z₂ u₂ = .failed →
    Sync d p c z₁ z₂ u₁ u₂
  | deadline : outcome d p c z₁ u₁ = .deadline → outcome d p c z₂ u₂ = .deadline →
    Sync d p c z₁ z₂ u₁ u₂
  | received {x y} : Terms d.frozen.policy (invocation c) →
    outcome d p c z₁ u₁ = .received x → outcome d p c z₂ u₂ = .received y →
    Sync d p c z₁ z₂ u₁ u₂

theorem coupled (bound : Bound d r host) {z₁ z₂ u₁ u₂}
    (sync : Sync d p c z₁ z₂ u₁ u₂) :
    Coupled d c (view d p c z₁ u₁) (view d p c z₂ u₂) := by
  cases sync with
  | failed left right => exact .failed left right
  | deadline left right => exact .deadline left right
  | received terms left right =>
    obtain ⟨ans,f,a⟩ := identifies bound terms left
    obtain ⟨ans',g,b⟩ := identifies bound terms right
    have eq := Option.some.inj (f.symm.trans g)
    subst ans'
    apply Coupled.clean left right rfl rfl
    have statement (tag : Digest) (bs : Bytes) (read : decode tag bs = some ans.val) :
        bs = reply tag (expectedReply d.frozen c) ↔ ans.val = expectedReply d.frozen c := by
      have size : c.input.size ≤ 4096 := by
        have range := bound.valid.1
        simp only [Terms,invocation,Array.length_toList] at terms
        unfold Policy.Valid at range
        omega
      constructor
      · intro h
        exact Option.some.inj (read.symm.trans ((decode_iff ..).mpr ⟨expected_valid size,h⟩))
      · intro h
        rw [← h]
        exact ((decode_iff ..).mp read).2
    exact (statement _ _ a).trans (statement _ _ b).symm

structure Dispatch where
  call : Call
  grants : Grants
  env : Conditions
  nonce : Digest
  run : Run

def step (d : Endpoint) (p : Program) (x : Dispatch) : Attempted :=
  ⟨x.call,x.grants,x.env,session d x.call p x.nonce x.run⟩

theorem connected (d : Endpoint) (p : Program) (xs : List Dispatch) (live : Bool) :
    Connected d live (xs.map (step d p)) := by
  induction xs generalizing live with
  | nil => exact .nil _
  | cons x xs ih => exact .cons (fun _ => transfer d x.call p x.nonce x.run) (ih _)

inductive Together (d : Endpoint) (p : Program) : List Dispatch → List Dispatch → Prop where
  | nil : Together d p [] []
  | cons {c e g h x y u v left right} :
    (g = [] ↔ h = []) → Sync d p c x y u v → Together d p left right →
    Together d p (⟨c,g,e,x,u⟩ :: left) (⟨c,h,e,y,v⟩ :: right)

theorem alignment (bound : Bound d r host) {xs ys} (pair : Together d p xs ys) :
    Aligned d ((xs.map (step d p)).map (projected d)) ((ys.map (step d p)).map (projected d)) := by
  induction pair with
  | nil => exact .nil
  | cons grants sync _ ih => exact .cons grants (coupled bound sync) ih

theorem history_eq (bound : Bound d r host) {xs ys} (pair : Together d p xs ys) (live : Bool) :
    publicHistory d live (xs.map (step d p)) = publicHistory d live (ys.map (step d p)) :=
  paired bound (connected ..) (connected ..) (alignment bound pair)

theorem erasure (bound : Bound d r host) (p : Program) (xs : List Dispatch) (live : Bool) :
    series d live ((xs.map (step d p)).map (fullSample d)) =
      series d live ((xs.map (step d p)).map (localSample d)) :=
  serial bound (connected ..)
end WorkerStream
