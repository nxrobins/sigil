import Functional.Wasm.Witness

-- Roots need not start at pc 0. Enter at the declaration selected by
-- the verified v9 root and witness a genuine, frame-free Public path.
namespace CompilationIdentity.Entry
open LambdaSigil.Combined Semantic Semantic.PublicRegionSecurity
open Functional.Wasm.Witness (initial shape formed release_self)

def startAt (pc : Nat) (m : SemanticProgram) := { initial m with pc := pc }

def active (root : UInt32) (m : SemanticProgram) (s : State) : Bool :=
  shape m s && !s.halted && !s.trapped &&
    match m.instructions[s.pc]? with
    | none => false
    | some i => i.functionId == root && decide (i.blockLabel = .pub)

theorem activity {root m s} (existsFn : ∃ f, functionById? m root = some f)
    (ok : active root m s = true) :
    ActiveState m root s ∧ ∃ i, m.instructions[s.pc]? = some i ∧ i.blockLabel = .pub := by
  simp only [active,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨wf,live⟩,safe⟩,fetch⟩ := ok
  obtain ⟨well,empty⟩ := formed wf
  split at fetch
  · contradiction
  · rename_i i found
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fetch
    have id : activeFunctionId root s.callStack = root := by rw [empty]; rfl
    exact ⟨⟨well,live,safe,existsFn,by rwa [id],⟨i,found,fetch.1.trans id.symm⟩,
      by rw [empty]; trivial⟩,i,found,fetch.2⟩

def finishes (root : UInt32) (pc : Nat) (m : SemanticProgram) (n : Nat) : Bool :=
  let atStep := fun k => (runPrefix m k (startAt pc m)).state
  let last := atStep n
  let result := atStep (n+1)
  (List.range (n+1)).all (fun k => active root m (atStep k)) &&
    (match m.instructions[last.pc]? with
     | some i => decide (i.op = .output)
     | none => false) &&
    shape m result && result.halted && !result.trapped

def check (root : UInt32) (m : SemanticProgram) : Bool :=
  match functionById? m root with
  | none => false
  | some f => (List.range 64).any (finishes root f.firstInstruction.toNat m)

structure Realized (root : UInt32) (pc : Nat) (m : SemanticProgram) : Prop where
  entry : RootEntryState m root (startAt pc m)
  cut : VerifiedPublicCutPoint m root (startAt pc m)
  publicLow : PublicLowEquivalent m (startAt pc m) (startAt pc m)
  ctLow : SecretCTLowEquivalent m (startAt pc m) (startAt pc m)
  aligned : ∀ n, ReleaseAlignedRaw m n (startAt pc m) (startAt pc m)
  completed : ∃ n, 0 < n ∧ n ≤ 64 ∧
    SuccessfulExecution m root n (startAt pc m) (runPrefix m n (startAt pc m)) ∧
    ∀ b ≥ n, SuccessfulRun m root b (startAt pc m) (runPrefix m n (startAt pc m))

theorem realized {root m} (ok : check root m = true) :
    ∃ f, functionById? m root = some f ∧ Realized root f.firstInstruction.toNat m := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i fn found
  refine ⟨fn,found,?_⟩
  let pc := fn.firstInstruction.toNat
  simp only [List.any_eq_true,List.mem_range] at ok
  obtain ⟨n,small,done⟩ := ok
  have start : RootEntryState m root (startAt pc m) :=
    ⟨rfl,rfl,rfl,fn,found,rfl⟩
  simp only [finishes,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range] at done
  obtain ⟨⟨⟨⟨path,last⟩,wf⟩,halt⟩,safe⟩ := done
  have atStep := fun k h => activity ⟨fn,found⟩ (path k h)
  obtain ⟨live,visible⟩ := atStep 0 (Nat.zero_lt_succ _)
  obtain ⟨well,empty⟩ := formed wf
  have before := path n (Nat.lt_succ_self _)
  simp only [active,Bool.and_eq_true] at before
  have noFrames := (formed before.1.1.1).2
  have completed : SuccessfulExecution m root (n+1) (startAt pc m)
      (runPrefix m (n+1) (startAt pc m)) := by
    refine ⟨rfl,Nat.zero_lt_succ _,fun k h => (atStep k h).1,well,halt,safe,empty,
      noFrames,?_⟩
    split at last
    · rename_i i h
      exact ⟨i,h,.inl (of_decide_eq_true last)⟩
    · contradiction
  refine ⟨start,⟨⟨startAt pc m,0,[],start,live.wellFormed,rfl⟩,live,visible⟩,?_,?_,
    fun n => release_self m n _,n+1,by omega,by omega,completed,
    fun _ le => .completes le completed⟩
  · simp [PublicLowEquivalent,CallStackPublicEquivalent,PublicDataEquivalent,
      PublicExternalEquivalent,PublicActorEquivalent,PublicAggregateEquivalent,startAt,initial]
  · simp [SecretCTLowEquivalent,CallStackSecretCTEquivalent,SecretCTAggregateEquivalent,
      SecretCTActorEquivalent,startAt,initial]

end CompilationIdentity.Entry
