import Functional.Wasm.Approval
import Functional.Wasm.Witness

/- The production raw claims and the guest theorem refer to different
   machines. This module fixes their inputs to one canonical record.
   It makes no simulation assumption between the raw and guest states. -/
namespace Functional.Wasm.Binding
open Catalogue Review

abbrev Bytes := List UInt8

structure Record where
  name : Bytes
  text : Bytes
  host : Bytes
  typed : Bytes
  desugared : Bytes
  a0 : Bytes
  a1 : Bytes
  a2 : Bytes
  csir : Bytes
  info : Bytes
  selection : Bytes
  inner : Bytes
  outer : Bytes

def Record.fields (r : Record) :=
  [r.name,r.text,r.host,r.typed,r.desugared,r.a0,r.a1,r.a2,
   r.csir,r.info,r.selection,r.inner,r.outer]

def Record.sections (r : Record) : Sections :=
  ⟨r.a0.toByteArray,r.a1.toByteArray,r.a2.toByteArray,
   r.selection.toByteArray,r.inner.toByteArray,r.outer.toByteArray⟩

def frames (tag : Nat) : List Bytes → Bytes
  | [] => []
  | head :: tail => UInt8.ofNat tag ::
      ((be 4 head.length).reverse ++ (head ++ frames (tag+1) tail))

def Record.encode (r : Record) :=
  [83,73,71,73,76,45,70,67,1] ++ frames 1 r.fields

theorem frames_unique {tag : Nat} {xs ys : List Bytes}
    (small : (frames tag xs).length ≤ 4194304)
    (same : frames tag xs = frames tag ys) : xs = ys := by
  induction xs generalizing ys tag with
  | nil => cases ys <;> simp_all [frames]
  | cons x xs ih =>
    cases ys with
    | nil => simp [frames] at same
    | cons y ys =>
      have other : (frames tag (y :: ys)).length ≤ 4194304 := same ▸ small
      simp only [frames,List.length_cons,List.length_append,List.length_reverse,be_length] at small other
      simp only [frames,List.cons.injEq,true_and] at same
      obtain ⟨len,rest⟩ := List.append_inj same (by simp [be_length])
      have sizes := congrArg readBE (List.reverse_injective len)
      rw [be_roundtrip _ _ (by omega),be_roundtrip _ _ (by omega)] at sizes
      obtain ⟨rfl,eq⟩ := List.append_inj rest sizes
      exact congrArg (List.cons _) (ih (by omega) eq)

theorem unique {x y : Record} (small : x.encode.length ≤ 4194304)
    (same : x.encode = y.encode) : x = y := by
  have parts := frames_unique (tag := 1) (xs := x.fields) (ys := y.fields)
    (by simp [Record.encode] at small; omega) (by simpa [Record.encode] using same)
  cases x
  cases y
  simp only [Record.fields,List.cons.injEq] at parts
  simp_all

open LambdaSigil.Combined
open V9.OccurrenceDataflowInvocation V9.OccurrenceKernel V9.OccurrenceKernelSecurity
open V9.PublicExecutionSecurity V9.PublicBisimulationSecurity Semantic.PublicRegionSecurity

theorem violation_nonzero (v : Violation) : packViolation v ≠ 0 := by
  intro h
  have clear := (UInt64.or_eq_zero_iff.mp h).2
  cases v with
  | mk kind node detail => cases kind <;> simp [ViolationKind.code] at clear

theorem verified (wire : ByteArray) :
    V9.OccurrenceKernel.verifyBytes wire = 0 ↔
    ∃ p, V9.decode wire = some p ∧ V9.OccurrenceKernel.verifyProgram p = none := by
  unfold V9.OccurrenceKernel.verifyBytes
  cases V9.decode wire with
  | none => simp [violation_nonzero]
  | some p =>
    cases h : V9.OccurrenceKernel.verifyProgram p <;> simp [h,violation_nonzero]

/-- The declaration's node id is supplied by the decoder. Only role 2,
    function 1 with the pilot's exact exported name and Public occurrence
    is eligible. The return payload retains its separate v9 ceiling. -/
def toolRoot (id : UInt32) : V9.FunctionRootContract :=
  ⟨id,1,0,0,"tool__tool_main",false,2,.pub,.pub⟩

def interface (host : Bytes) (p : V9.Program) : Bool :=
  p.wireVersion == 9 && p.hostProfile.isSome && p.hostProfileBytes.data.toList == host &&
    p.ffiBindings.isEmpty && p.actorBindings.isEmpty &&
    match p.roots.toList with
    | [root] => decide (root = toolRoot root.nodeId)
    | _ => false

/-- The occurrence kernel checks a different machine from the retained
    raw SecretCT premise. Always run the additional semantic check. -/
def verify (r : Record) : Bool :=
  let wire := r.csir.toByteArray
  V9.OccurrenceKernel.verifyBytes wire == 0 &&
    match V9.decode wire with
    | none => false
    | some p => interface r.host p && (semanticProgramNode? p.base).isSome &&
        (Semantic.verifyProgramWithRawSemantics p.base).isNone &&
        Witness.check (Semantic.semanticProgramOf p.base) &&
        match analyze? p with
        | none => false
        | some a => Witness.check (rawSemanticProgram p a)

def SecretCT (p : V9.Program) : Prop :=
  let m := Semantic.semanticProgramOf p.base
  ∀ fuel left right, Semantic.StateWellFormed m left → Semantic.StateWellFormed m right →
    Semantic.SecretCTLowEquivalent m left right → Semantic.ReleaseAlignedRaw m fuel left right →
    Semantic.publicEvents (Semantic.runPrefix m fuel left).events =
      Semantic.publicEvents (Semantic.runPrefix m fuel right).events

def Public (p : V9.Program) (a : Analysis) : Prop :=
  let m := rawSemanticProgram p a
  ∀ root leftFuel rightFuel left right leftResult rightResult,
    VerifiedPublicCutPoint m root left → VerifiedPublicCutPoint m root right →
    Semantic.StateWellFormed m left → Semantic.StateWellFormed m right →
    Semantic.PublicLowEquivalent m left right → left.externalInputs = right.externalInputs →
    SuccessfulRun m root leftFuel left leftResult →
    SuccessfulRun m root rightFuel right rightResult →
    ReleaseSynchronization.releaseTrace leftResult.events =
      ReleaseSynchronization.releaseTrace rightResult.events →
    PublicExecutionConclusion m leftResult rightResult

structure Raw (r : Record) (p : V9.Program) (a : Analysis) : Prop where
  decoded : V9.decode r.csir.toByteArray = some p
  version : p.wireVersion = 9
  host : p.hostProfile.isSome = true ∧ p.hostProfileBytes.data.toList = r.host
  closed : p.ffiBindings.isEmpty = true ∧ p.actorBindings.isEmpty = true
  root : ∃ id, p.roots.toList = [toolRoot id]
  checked : V9.OccurrenceKernel.verifyProgram p = none
  retained : ProgramSafe p.base
  analyzed : analyze? p = some a
  occurrence : V9OccurrenceJudgment p
  prefixStart : Witness.Realized (Semantic.semanticProgramOf p.base)
  occurrenceStart : Witness.Realized (rawSemanticProgram p a)
  secret : SecretCT p
  publicRuns : Public p a

theorem raw {r : Record} (ok : verify r = true) : ∃ p a, Raw r p a := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨accepted,checks⟩ := ok
  obtain ⟨p,decoded,checked⟩ := (verified _).mp accepted
  rw [decoded] at checks
  simp only [interface,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at checks
  obtain ⟨⟨base,ctStart⟩,pubStart⟩ := checks
  obtain ⟨⟨⟨⟨⟨⟨⟨version,host⟩,bytes⟩,ffi⟩,actors⟩,roots⟩,manifest⟩,rawOK⟩ := base
  have retained := (linked_raw_semantic_verifier_acceptance_iff _).mpr ⟨manifest,rawOK⟩
  have judgment := v9_occurrence_verifier_sound checked
  obtain ⟨a,_,analysis,_⟩ := judgment
  rw [analysis] at pubStart
  refine ⟨p,a,decoded,version,⟨host,bytes⟩,⟨ffi,actors⟩,?_,checked,retained,analysis,
    v9_occurrence_verifier_sound checked,Witness.realized ctStart,Witness.realized pubStart,?_,?_⟩
  · split at roots
    · rename_i root eq
      exact ⟨root.nodeId,eq.trans (congrArg (fun v => [v]) (of_decide_eq_true roots))⟩
    · contradiction
  · intro fuel l h
    exact RawClaimSurface.secretCT_delimited_release_trace_equality retained
  · intro root lf rf l h lr rr
    exact RawClaimSurface.public_delimited_release_noninterference
      p a root lf rf l h lr rr checked analysis

theorem raw_unique {r : Record} {p q a b} (h : Raw r p a) (k : Raw r q b) :
    p = q ∧ a = b := by
  obtain rfl := Option.some.inj (h.decoded.symm.trans k.decoded)
  exact ⟨rfl,Option.some.inj (h.analyzed.symm.trans k.analyzed)⟩

open Deployment

/-- A proof is issued for these exact bytes. Trusted capture relates
    the projection to the source and to AIR and normalizes the signed
    certificate. No relation between two raw machines is assumed. -/
structure Certified (c : Contract) (bytes host : Bytes) (r : Record) : Prop where
  fits : r.encode.length ≤ 4194304
  exactBytes : r.encode = bytes
  provider : r.host = host
  single : r.name = "pilot.sigil".toUTF8.data.toList
  unchanged : r.typed = r.desugared
  verifiedRaw : ∃ p a, Raw r p a
  guest : matchesContract c r.sections = true
  start : Approval.ForImage c r.sections

theorem certify {c : Contract} {bytes host : Bytes} {r : Record}
    (size : bytes.length ≤ 4194304) (same : r.encode = bytes)
    (provider : r.host = host) (file : r.name = "pilot.sigil".toUTF8.data.toList)
    (identity : r.typed = r.desugared)
    (ok : matchesContract c r.sections = true) (run : verify r = true) :
    Certified c bytes host r :=
  ⟨by rwa [same],same,provider,file,identity,raw run,ok,Approval.for_image ok⟩

theorem unambiguous {c k : Contract} {bytes host other : Bytes} {r u : Record}
    (first : Certified c bytes host r) (second : Certified k bytes other u) :
    r = u ∧ host = other ∧ c = k := by
  obtain rfl := unique first.fits (first.exactBytes.trans second.exactBytes.symm)
  obtain ⟨s,hc,hs,_⟩ := Security.catalogue_security first.guest
  obtain ⟨t,hk,ht,_⟩ := Security.catalogue_security second.guest
  have same := Security.chosen_subject hs.launchable.1 ht.launchable.1
  exact ⟨rfl,first.provider.symm.trans second.provider,hc.symm.trans ((congrArg contract same).trans hk)⟩

variable {α : Type}

/-- A signed reader and the production claims are tied to the same M1
    record, down to the source bytes and every execution section. The
    cold isolated worker has a fixed entry and needs no hit assumption. -/
theorem aligned {q : Deployment.State α} {last i} {d : Publication α} {t : Approval.Context}
    (path : Restart.History (readBE t.domain.val) (.offline last) q)
    (owns : holds d i q)
    {r : Record} {host : Bytes}
    (evidence : Certified d.frozen.policy.required d.held.record host r)
    (name : d.frozen.name = r.name) (text : d.frozen.text = r.text)
    (parts : d.held.sections = r.sections) :
    ∃ p a s, Raw r p a ∧ contract s = d.frozen.policy.required ∧
      Security.ModelSecurity s r.sections ∧
      ∀ allow fresh shown (xs : Array UInt8) b,
        Approval.gate allow t d fresh shown xs.size b 0 →
        allow t d.frozen.policy d.frozen.digests ∧ fresh = some d.held ∧
        shown.name = r.name ∧ shown.text = r.text ∧ shown = d.frozen.original ∧
        Completion s r.sections (freshRequest r.sections.inner.data.toList) xs b := by
  obtain ⟨p,a,checked⟩ := evidence.verifiedRaw
  obtain ⟨s,hc,hs,calls⟩ := Approval.aligned path owns
  refine ⟨p,a,s,checked,hc,by rwa [← parts],?_⟩
  intro allow fresh shown xs b accepted
  obtain ⟨allowed,eq,hshow,_,done⟩ :=
    calls allow fresh shown (freshRequest d.held.sections.inner.data.toList)
      xs b accepted hs.launchable.1.2
  subst shown
  exact ⟨allowed,eq,name,text,rfl,by rwa [← parts]⟩

end Functional.Wasm.Binding
