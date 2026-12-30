import WorkerRequest.Record

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Trusted build inputs. Both digests of the proof tree are supplied
    independently. Never infer record identity from a hash comparison. -/
structure Build where
  supported : Bool
  hash : HashFrame
  compiler : Digest
  runtime : Digest
  proof : Digest
  pinned : Digest
  kernel : Digest

def seals (b : Build) (record : Bytes) : Bytes :=
  (b.hash record).val ++ b.compiler.val ++ b.runtime.val ++ b.proof.val ++ b.kernel.val

theorem seals_size (b : Build) (record : Bytes) : (seals b record).length = 160 := by
  simp [seals,(b.hash record).property,b.compiler.property,b.runtime.property,b.proof.property,
    b.kernel.property]

/-- A successful fresh solver-enabled capture under the fixed ephemeral
    host. Certificate encoding failure supplies none. Binary validation
    includes profile, export and initialization restrictions of the image.
    These results and the correspondence to Rust are trusted premises. -/
structure Capture where
  record : Binding.Record
  stable : Option Bytes
  emitted : Bytes
  binary : Bool

structure Job where
  build : Build
  restricted : Bool
  readComplete : Bool
  compile : Bytes → Bytes → Option Capture

/-- Reconstruct the complete companion, keeping the original policy
    header. The captured record still needs a separate exact replay. -/
def companion (b : Build) (p : Policy) (record : Bytes) := header p ++ seals b record

def checkSubject (b : Build) (x : Packet) : Bool :=
  b.supported && b.proof.val == b.pinned.val &&
    companion b x.frozen.policy x.record == x.frozen.original.companion

def checkFresh (b : Build) (x : Packet) (f : Capture) : Bool :=
  replay f.record x.record &&
  companion b x.frozen.policy f.record.encode == x.frozen.original.companion &&
  f.stable == some x.cert &&
  matchesContract x.frozen.policy.required f.record.sections &&
  f.emitted == f.record.inner && f.binary

/-- Refusals produce no launch. Only the checked image and the operation
    decoded from the request can reach the install or call continuation. -/
def prepareChild (j : Job) (xs : Bytes) : Option (Packet × Capture) := do
  if !j.restricted || !j.readComplete then none else
  let x ← parse xs
  if !checkSubject j.build x then none else
  let f ← j.compile x.frozen.name x.frozen.text
  if checkFresh j.build x f then some (x,f) else none

structure Authorized (j : Job) (xs : Bytes) (x : Packet) (f : Capture) : Prop where
  limits : j.restricted = true
  complete : j.readComplete = true
  good : Good x
  exact : xs = wire x
  profile : j.build.supported = true
  proof : j.build.proof = j.build.pinned
  digests : x.frozen.digests = seals j.build x.record
  fresh : j.compile x.frozen.name x.frozen.text = some f
  record : x.record = f.record.encode
  certificate : f.stable = some x.cert
  image : matchesContract x.frozen.policy.required f.record.sections = true
  emitted : f.emitted = f.record.inner
  binary : f.binary = true

theorem subject_iff (b : Build) (x : Packet) :
    checkSubject b x = true ↔ b.supported = true ∧ b.proof = b.pinned ∧
      x.frozen.digests = seals b x.record := by
  simp only [checkSubject,Bool.and_eq_true,beq_iff_eq,companion,Frozen.original,
    List.append_cancel_left_eq,← Subtype.ext_iff]
  tauto

theorem checked_iff (b : Build) (x : Packet) (f : Capture) (ok : Good x)
    (digests : x.frozen.digests = seals b x.record) :
    checkFresh b x f = true ↔ x.record = f.record.encode ∧ f.stable = some x.cert ∧
      matchesContract x.frozen.policy.required f.record.sections = true ∧
      f.emitted = f.record.inner ∧ f.binary = true := by
  simp only [checkFresh,Bool.and_eq_true,beq_iff_eq,replay_iff,ok.2.2.2.1,true_and]
  have same (h : x.record = f.record.encode) :
      companion b x.frozen.policy f.record.encode = x.frozen.original.companion := by
    simp only [companion,Frozen.original,digests,h]
  tauto

theorem prepares (j : Job) (xs : Bytes) (x : Packet) (f : Capture) :
    prepareChild j xs = some (x,f) ↔ Authorized j xs x f := by
  unfold prepareChild
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i allowed
      simp at allowed
      obtain ⟨y,read,tail⟩ := Option.bind_eq_some_iff.mp h
      split at tail
      · contradiction
      · rename_i sub
        simp at sub
        obtain ⟨a,compiled,checked⟩ := Option.bind_eq_some_iff.mp tail
        split at checked
        · rename_i all
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj checked)
          obtain ⟨good,eq⟩ := parsed read
          obtain ⟨host,proof,sealed⟩ := (subject_iff ..).mp sub
          obtain ⟨record,cert,image,emitted,binary⟩ := (checked_iff _ _ _ good sealed).mp all
          exact ⟨allowed.1,allowed.2,good,eq,host,proof,sealed,compiled,record,cert,image,emitted,binary⟩
        · contradiction
  · intro valid
    have sub := (subject_iff ..).mpr ⟨valid.profile,valid.proof,valid.digests⟩
    have pass := (checked_iff _ _ _ valid.good valid.digests).mpr
      ⟨valid.record,valid.certificate,valid.image,valid.emitted,valid.binary⟩
    simp [valid.limits,valid.complete,(parse_iff ..).mpr ⟨valid.good,valid.exact⟩,sub,
      valid.fresh,pass]
end WorkerRequest
