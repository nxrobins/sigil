import WorkerStream.Finish

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Observations during the parent's recheck of the privately staged
    program. readOK covers open, metadata, all reads and final EOF.
    mode is the low twelve mode bits observed by the parent. -/
structure Image where
  start : Nat
  readOK : Bool
  regular : Bool
  mode : Nat
  size : Nat
  chunks : List Attempt
  eofTime : Nat
  launchTime : Nat
  spawned : Bool

/-- Total bytes read so far may never exceed the stat result. -/
def scan (size n : Nat) (eofTime : Nat) : List Attempt → Result Unit
  | [] =>
    if wall ≤ eofTime then .deadline
    else if n = size then .ok () else .failed
  | x :: xs =>
    if wall ≤ x.elapsed then .deadline
    else if x.bytes = [] ∨ x.bytes.length > 32768 ∨ n + x.bytes.length > size then .failed
    else scan size (n + x.bytes.length) eofTime xs

def ReadAll (size n eofTime : Nat) (chunks : List Attempt) : Prop :=
  (∀ x ∈ chunks, x.elapsed < wall ∧ x.bytes ≠ [] ∧ x.bytes.length ≤ 32768) ∧
    eofTime < wall ∧ n + (collect chunks).length = size

theorem scan_iff (size n last : Nat) (chunks : List Attempt) :
    scan size n last chunks = .ok () ↔ ReadAll size n last chunks := by
  induction chunks generalizing n with
  | nil =>
    simp only [scan,ReadAll,collect,List.flatMap_nil,List.length_nil,Nat.add_zero]
    split_ifs <;> simp_all
    omega
  | cons a xs ih =>
    have len : (collect (a :: xs)).length = a.bytes.length + (collect xs).length := by
      simp [collect]
    rw [scan]
    split_ifs <;> simp only [ih,ReadAll,len,List.mem_cons] <;> grind

def launch (pin : Digest) (hash : HashFrame) (x : Image) : Result Unit :=
  if wall ≤ x.start then .deadline
  else if !x.readOK || !x.regular || x.mode != 320 || x.size > 536870912 then .failed
  else match scan x.size 0 x.eofTime x.chunks with
    | .failed => .failed
    | .deadline => .deadline
    | .ok () =>
      if (hash (collect x.chunks)).val != pin.val then .failed
      else if wall ≤ x.launchTime then .deadline
      else if x.spawned then .ok () else .failed

def Checked (pin : Digest) (hash : HashFrame) (x : Image) : Prop :=
  x.start < wall ∧ x.readOK = true ∧ x.regular = true ∧ x.mode = 320 ∧
    x.size ≤ 536870912 ∧ ReadAll x.size 0 x.eofTime x.chunks ∧
    hash (collect x.chunks) = pin ∧ x.launchTime < wall ∧ x.spawned = true

theorem launch_iff (pin : Digest) (hash : HashFrame) (x : Image) :
    launch pin hash x = .ok () ↔ Checked pin hash x := by
  unfold launch Checked
  rw [← scan_iff]
  have same : (hash (collect x.chunks)).val = pin.val ↔ hash (collect x.chunks) = pin :=
    Subtype.ext_iff.symm
  cases scan x.size 0 x.eofTime x.chunks <;>
    simp only [Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne,ne_eq,decide_eq_true_eq,same] <;>
    split_ifs <;> grind
end WorkerStream
