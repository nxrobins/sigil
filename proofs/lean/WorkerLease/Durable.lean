import WorkerLease.Retire

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A successful read of a signed-role file returns its validated stamp.
    Bad role, bytes, path, metadata or read result contributes none. -/
structure Readback where
  process : Bool
  anchor : Option Restart.Stamp
  ledger : Option Restart.Stamp

def Readback.good (v : Readback) (key gen : Nat) :=
  v.process && decide (Restart.recover key gen v.anchor v.ledger = some gen)

def ExactCopies (v : Readback) (key gen : Nat) : Prop :=
  v.process = true ∧ 0 < key ∧ key < 2^256 ∧ gen < 2^64 ∧
  v.anchor = some ⟨true,key,gen⟩ ∧ v.ledger = some ⟨false,key,gen⟩

theorem good_iff (v : Readback) (key gen : Nat) :
    v.good key gen = true ↔ ExactCopies v key gen := by
  simp [Readback.good,ExactCopies,Restart.recover_iff]

def Readback.intact (key gen : Nat) : Readback :=
  ⟨true,some ⟨true,key,gen⟩,some ⟨false,key,gen⟩⟩

theorem intact_good {key gen : Nat} (range : 0 < key ∧ key < 2^256) (small : gen < 2^64) :
    (Readback.intact key gen).good key gen = true :=
  (good_iff ..).mpr ⟨rfl,range.1,range.2,small,rfl,rfl⟩

def check (s : Slot) (v : Readback) (key gen : Nat) : Bool :=
  !s.failed && v.good key gen

theorem check_iff (s : Slot) (v : Readback) (key gen : Nat) :
    check s v key gen = true ↔ s.failed = false ∧ ExactCopies v key gen := by
  simp [check,good_iff]

theorem check_step (s : Slot) (i : Nat) (v : Readback) (key gen : Nat) :
    (advance s (.probe i (v.good key gen))).failed = !check s v key gen := by
  simp [advance,check]

theorem sticky {s t : Slot} {xs} (lost : s.failed = true)
    (run : replay s xs = some t) : t.failed = true := by
  induction xs generalizing s with
  | nil => simp [replay] at run; exact run ▸ lost
  | cons op ops ih =>
    obtain ⟨_,tail⟩ := cons_iff.mp run
    apply ih _ tail
    cases op <;> simp [advance,lost]

theorem failure_seen {s t : Slot} {xs ys} {i : Nat}
    (run : replay s (xs ++ .probe i false :: ys) = some t) : t.failed = true := by
  obtain ⟨mid,_,last⟩ := append_iff.mp run
  exact sticky (by simp [advance]) (cons_iff.mp last).2

theorem no_recovery {s t : Slot} {xs} {i : Nat} {v : Readback} {key gen}
    (failed : check s v key gen = false)
    (run : replay (advance s (.probe i (v.good key gen))) xs = some t)
    (other : Readback) : check t other key gen = false := by
  have broken := sticky (by rw [check_step,failed]; rfl) run
  simp [check,broken]

end WorkerLease
