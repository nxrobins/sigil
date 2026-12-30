import WorkerStartup.Trace

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Profile and path decoding are observations from the operator parser.
    Successful decoding fixes the operator's route name independently
    from the handler's route and its configured service budget. -/
structure Opening where
  parsed : Fault := none
  routeName : String
  route : Route
  minimum : Nat
  privateStage : Bool := true
  pinned : Fault := none
  acquisition : Fault := none
  previous : Nat
  recovered : WorkerLease.Readback
  unchanged : WorkerLease.Readback
  writeAnchor : Bool := true
  writeLedger : Bool := true
  committed : WorkerLease.Readback

def routeName : Route → String
  | .forge => "forge"
  | .mcp => "mcp"
  | .library => "library"
  | .serve _ => "serve"

def fuel (p : Policy) : Route → Bool
  | .serve n => decide (0 < n ∧ n ≤ p.ceiling ∧ sufficient p.required p.limit ≤ n)
  | _ => true

def select (a : Opening) (p : Policy) :=
  if a.routeName = routeName a.route then test (fuel p a.route) else unsupported

theorem selected (a : Opening) (p : Policy) :
    select a p = none ↔ a.routeName = routeName a.route ∧ fuel p a.route = true := by
  unfold select
  split <;> simp_all [test,unsupported,rejected]

theorem serve_budget {a : Opening} {p : Policy} {n} (service : a.route = .serve n)
    (ok : select a p = none) :
    0 < n ∧ n ≤ p.ceiling ∧ sufficient p.required p.limit ≤ n := by
  simpa [service,fuel] using ((selected ..).mp ok).2

def config (a : Opening) (p : Policy) : Fault :=
  if a.parsed.isSome then a.parsed else
  if 0 < p.generation ∧ p.generation < 2^64 ∧ p.limit ≤ 4096 ∧
      sufficient p.required p.limit ≤ p.ceiling ∧ p.ceiling < 2^64 ∧
      a.minimum < p.generation then none else rejected

def acquire (a : Opening) (key : Nat) : Fault :=
  if a.acquisition.isSome then a.acquisition else
  if a.recovered.good key a.previous then
    test (decide (a.minimum ≤ a.previous)) else persistence

def reserve (a : Opening) (key gen : Nat) : Fault :=
  if a.previous < gen then
    test (a.unchanged.good key a.previous && a.writeAnchor && a.writeLedger &&
      a.committed.good key gen) persistence
  else rejected

def opening (a : Opening) (key : Nat) (p : Policy) : List Check :=
  [("config",config a p),("route",select a p),("stage",test a.privateStage unmet),
    ("pin",a.pinned),("open",acquire a key),("reserve",reserve a key p.generation)]

structure Reserved (a : Opening) (key : Nat) (p : Policy) : Prop where
  valid : p.Valid
  selected : select a p = none
  floor : a.minimum ≤ a.previous
  newer : a.previous < p.generation
  initial : WorkerLease.ExactCopies a.recovered key a.previous
  current : WorkerLease.ExactCopies a.unchanged key a.previous
  synced : a.writeAnchor = true ∧ a.writeLedger = true
  copies : WorkerLease.ExactCopies a.committed key p.generation

theorem valid_policy {a : Opening} {p : Policy} (h : config a p = none) : p.Valid := by
  unfold config at h
  split at h
  · simp_all
  split at h
  · rename_i valid
    exact ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1,valid.2.2.2.2.1⟩
  · contradiction

theorem acquired {a : Opening} {key} (h : acquire a key = none) :
    WorkerLease.ExactCopies a.recovered key a.previous ∧ a.minimum ≤ a.previous := by
  unfold acquire at h
  split at h
  · simp_all
  split at h
  · rename_i old
    rw [test_ok (by decide : rejected ≠ none),decide_eq_true_eq] at h
    exact ⟨(WorkerLease.good_iff ..).mp old,h⟩
  · contradiction

theorem reserved {a : Opening} {key p} (h : good (opening a key p)) :
    Reserved a key p := by
  obtain ⟨ok,route,_,_,first,advance,_⟩ := h
  obtain ⟨old,floor⟩ := acquired first
  unfold reserve at advance
  split at advance
  · rename_i newer
    rw [test_ok (by decide : persistence ≠ none)] at advance
    simp only [Bool.and_eq_true,WorkerLease.good_iff] at advance
    exact ⟨valid_policy ok,route,floor,newer,old,advance.1.1.1,
      ⟨advance.1.1.2,advance.1.2⟩,advance.2⟩
  · contradiction

/-- Even when loading or admission fails afterwards, a fresh open with
    the same protected anchor cannot reuse the generation. -/
theorem no_reuse {a b : Opening} {key p q} (h : Reserved a key p)
    (kept : b.recovered.anchor = a.committed.anchor)
    (next : good (opening b key q)) : p.generation < q.generation := by
  have m := reserved next
  have same := h.copies.2.2.2.2.1.symm.trans (kept.symm.trans m.initial.2.2.2.2.1)
  have eq : p.generation = b.previous := by
    simp [Restart.Stamp.mk.injEq] at same
    exact same
  exact eq.symm ▸ m.newer

theorem interrupted {a : Opening} {key gen floor anchor ledger high}
    (newer : a.previous < gen)
    (write : Restart.WriteImage key a.previous gen anchor ledger)
    (read : Restart.recover key floor anchor ledger = some high) :
    high = a.previous ∨ high = gen := by
  rcases Restart.interruption newer write read with old | fresh
  · exact .inl old.1
  · exact .inr fresh.1

end WorkerStartup
