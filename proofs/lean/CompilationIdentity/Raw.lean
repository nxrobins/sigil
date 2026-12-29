import CompilationIdentity.Entry
import ResultCarrier.Audit

namespace CompilationIdentity
open Fallible
open Functional.Wasm (Bytes)
open LambdaSigil.Combined
open V9.OccurrenceDataflowInvocation V9.OccurrenceKernel V9.OccurrenceKernelSecurity
open V9.PublicExecutionSecurity V9.PublicBisimulationSecurity Semantic.PublicRegionSecurity

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

-- V9 uses one-based function ids. The Wasm binary has eight imports.
def rootId : Order → UInt32
  | .libraryFirst => 5
  | .toolFirst => 3

def entryIndex (o) := 8 + ((rootId o).toNat - 1)

def declaration (r : ResultWasm.Role) (i : Nat) : V9.FunctionRootContract :=
  let (exported, role) : String × UInt8 := match r with
    | .entry => ("tool__tool_main",2)
    | .init => ("result__init",1)
    | .digit => ("tool__digit",0)
    | .pair => ("tool__pair",0)
    | .identity => ("identity__i64",0)
  ⟨UInt32.ofNat (759 + 2*i), UInt32.ofNat (i+1), 0,0,exported,false,role,.pub,.pub⟩

def roots (o) := (ResultWasm.roles o).zipIdx.map fun (r,i) => declaration r i

theorem selected (o) :
    ((roots o).filter (fun r => r.role == 2)).map (fun r => (r.functionId,r.exportName)) =
        [(rootId o,"tool__tool_main")] ∧
    (ResultWasm.roles o)[(rootId o).toNat - 1]? = some .entry ∧
    ((ResultWasm.exports o).filter (fun p => p.1 == "tool__tool_main")) =
      [("tool__tool_main",.func (entryIndex o))] := by
  cases o <;> exact ⟨rfl,rfl,rfl⟩

def interface (o) (host : Bytes) (p : V9.Program) :=
  p.wireVersion == 9 && p.hostProfile.isSome && p.hostProfileBytes.data.toList == host &&
    p.ffiBindings.isEmpty && p.actorBindings.isEmpty && decide (p.roots.toList = roots o)

def verify (o : Order) (host : Bytes) (wire : ByteArray) : Bool :=
  match V9.decode wire with
  | none => false
  | some p => interface o host p && (V9.OccurrenceKernel.verifyProgram p).isNone &&
      (semanticProgramNode? p.base).isSome &&
      (Semantic.verifyProgramWithRawSemantics p.base).isNone &&
      Entry.check (rootId o) (Semantic.semanticProgramOf p.base) &&
      match analyze? p with
      | none => false
      | some a => Entry.check (rootId o) (rawSemanticProgram p a)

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

def Starts (o) (m : Semantic.SemanticProgram) :=
  ∃ f, Semantic.functionById? m (rootId o) = some f ∧
    Entry.Realized (rootId o) f.firstInstruction.toNat m

structure Raw (o : Order) (host : Bytes) (wire : ByteArray) (p : V9.Program) (a : Analysis) : Prop where
  decoded : V9.decode wire = some p
  version : p.wireVersion = 9
  profile : p.hostProfile.isSome = true ∧ p.hostProfileBytes.data.toList = host
  closed : p.ffiBindings.isEmpty = true ∧ p.actorBindings.isEmpty = true
  declarations : p.roots.toList = roots o
  checked : V9.OccurrenceKernel.verifyProgram p = none
  retained : ProgramSafe p.base
  analyzed : analyze? p = some a
  occurrence : V9OccurrenceJudgment p
  prefixStart : Starts o (Semantic.semanticProgramOf p.base)
  occurrenceStart : Starts o (rawSemanticProgram p a)
  secret : SecretCT p
  publicRuns : Public p a

theorem raw {o host wire} (ok : verify o host wire = true) :
    ∃ p a, Raw o host wire p a := by
  unfold verify at ok
  split at ok
  · contradiction
  rename_i p decoded
  simp only [interface,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨base,ctStart⟩,pubStart⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨version,host⟩,bytes⟩,ffi⟩,actors⟩,rs⟩,checked⟩,manifest⟩,rawOK⟩ := base
  have retained := (linked_raw_semantic_verifier_acceptance_iff _).mpr ⟨manifest,rawOK⟩
  have judgment := v9_occurrence_verifier_sound checked
  obtain ⟨a,_,analysis,_⟩ := judgment
  rw [analysis] at pubStart
  refine ⟨p,a,decoded,version,⟨host,bytes⟩,⟨ffi,actors⟩,rs,checked,retained,analysis,
    v9_occurrence_verifier_sound checked,Entry.realized ctStart,Entry.realized pubStart,?_,?_⟩
  · intro fuel l h
    exact RawClaimSurface.secretCT_delimited_release_trace_equality retained
  · intro root lf rf l h lr rr
    exact RawClaimSurface.public_delimited_release_noninterference
      p a root lf rf l h lr rr checked analysis

theorem raw_unique {o u h k b p q a c} (x : Raw o h b p a) (y : Raw u k b q c) :
    p = q ∧ a = c ∧ h = k ∧ o = u := by
  obtain rfl := Option.some.inj (x.decoded.symm.trans y.decoded)
  have eq := x.declarations.symm.trans y.declarations
  refine ⟨rfl, Option.some.inj (x.analyzed.symm.trans y.analyzed),x.profile.2.symm.trans y.profile.2,?_⟩
  have diff : roots .libraryFirst ≠ roots .toolFirst := by decide +kernel
  cases o <;> cases u <;> first | rfl | contradiction

end CompilationIdentity
