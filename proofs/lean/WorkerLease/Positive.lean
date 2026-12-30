import WorkerLease.Service

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A reader already inside when the controller takes and retires
    the slot. Both durable reads succeed, then the old reader leaves. -/
def draining (key gen : Nat) : Window where
  id := 0
  arrival := [.upgrade 0,.first 0,.lock 0]
  atGuard := {guards := [0]}
  before := []
  initial := {readers := [0]}
  first := .intact key gen
  during := [.take,.retire]
  final := {mode := .retiring,readers := [0]}
  last := .intact key gen
  after := []
  out := {mode := .retiring,readers := [0]}

variable {key gen : Nat} {p : Program} {d : Endpoint} {r : Binding.Record} {host : Bytes}
  {last : Nat} {c : Call} {g : Grants} {e : Conditions} {t : Approval.Context}

theorem drains (range : 0 < key ∧ key < 2^256) (small : gen < 2^64) :
    (draining key gen).Recorded key gen ∧
    replay (draining key gen).out [.leave 0,.clear] = some {mode := .cleared} := by
  have good := intact_good range small
  refine ⟨⟨rfl,rfl,rfl,?_,?_,rfl⟩,rfl⟩
  · simp only [Window.start,draining,good]
    rfl
  · simp only [Window.finish,draining,good]
    rfl

theorem draining_checks (range : 0 < key ∧ key < 2^256) (small : gen < 2^64)
    (h : e.reader = true ∧ e.initialLease = true ∧ e.finalLease = true) :
    (draining key gen).observe key gen e = e := by
  cases e
  simp [draining,Window.observe,check,intact_good range small,enabled,accepting] at h ⊢
  grind

/-- Success while the writer drains. No pre-existing abstract reader,
    accepted worker bytes, or assumed successful comparison is needed. -/
theorem completion (bound : Bound d r host) (z : Digest)
    (range : 0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256)
    (newer : last < generation d)
    {img setup} (checkImage : Checked p.pin p.hashImage img) (resources : Installed p.os setup)
    (ready : Ready d c g e)
    (rest : e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true)
    (works : Works p d r c (expectedReply d.frozen c)) :
    let w := draining (readBE t.domain.val) (generation d)
    Opened d p last ∧ w.Recorded (readBE t.domain.val) (generation d) ∧
    w.out.mode = .retiring ∧ replay w.out [.leave 0,.clear] = some {mode := .cleared} ∧
    ∃ u, verdict d t w e p c g z u 0 = .returned (expectedReply d.frozen c) := by
  intro w
  have small : generation d < 2^64 := bound.valid.1.2.1
  obtain ⟨start,ack⟩ := attainable_install bound works.1 z checkImage resources
  obtain ⟨u,done⟩ := attainable_call bound z checkImage resources ready rest works
  obtain ⟨recorded,release⟩ := drains range small
  refine ⟨⟨newer,z,start,_,ack⟩,recorded,rfl,release,u,?_⟩
  have fields := (began ..).mp ready.1
  have env := draining_checks (e := e) range small ⟨fields.2.1,fields.2.2.1,rest.2.2.1⟩
  have time : timed e 0 = e := by
    have h := rest.2.2.2
    cases e
    simp [timed,wall] at h ⊢
    exact h
  unfold verdict gate
  rw [show w.observe _ _ e = e from env,time]
  exact done

/-- Two histories can disagree about the other readers, guard queue,
    data chunking, nonces, and where the writer ran. Pair only the
    three public gate results, deadline class and transport outcomes. -/
theorem paired (bound : Bound d r host) {l m : Window} {z z' : Digest} {u v : Run}
    {g' : Grants} {ns ms : Nat}
    (grants : g = [] ↔ g' = [])
    (flags : (gate t d l e).reader = (gate t d m e).reader ∧
      (gate t d l e).initialLease = (gate t d m e).initialLease ∧
      (gate t d l e).finalLease = (gate t d m e).finalLease)
    (clock : ns < wall ↔ ms < wall)
    (streams : WorkerStream.Sync d p c z z' u v) :
    verdict d t l e p c g z u ns = verdict d t m e p c g' z' v ms := by
  have eq : timed (gate t d l e) ns = timed (gate t d m e) ms := by
    simp only [timed,gate,Window.observe,Conditions.mk.injEq] at flags ⊢
    simp [flags,clock]
  unfold verdict
  rw [eq]
  exact decision_eq grants (coupled bound streams) _

end WorkerLease
