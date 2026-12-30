import LambdaSigil.RawClaimSurface

/- A finite witness check for both production raw machines. This is a
   non-vacuity test of their relational domains. It does not treat a raw
   zero-payload state as a Wasm ABI encoding. -/
namespace Functional.Wasm.Witness
open LambdaSigil.Combined Semantic Semantic.PublicRegionSecurity

def initial (m : SemanticProgram) : State :=
  { pc := 0
    values := m.valueLabels.map fun label => ⟨label,0⟩
    aggregates := Array.replicate m.valueLabels.size []
    capabilityBalances := #[] }

def shape (m : SemanticProgram) (s : State) : Bool :=
  s.values.size == m.valueLabels.size && s.aggregates.size == m.valueLabels.size &&
    decide (s.pc ≤ m.instructions.size) && s.callStack.isEmpty &&
    s.externalCursors.size == 0 && s.externalInputs.size == 0

theorem formed {m s} (ok : shape m s = true) :
    StateWellFormed m s ∧ s.callStack = [] := by
  simp only [shape,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨v,a⟩,pc⟩,stack⟩,c⟩,e⟩ := ok
  exact ⟨⟨v,a,.inl pc,⟨c.trans e.symm,fun _ h => by omega⟩,by simp [stack]⟩,stack⟩

def active (m : SemanticProgram) (s : State) : Bool :=
  shape m s && !s.halted && !s.trapped &&
    match m.instructions[s.pc]? with
    | none => false
    | some i => i.functionId == 1 && decide (i.blockLabel = .pub)

theorem activity {m s} (existsFn : ∃ f, functionById? m 1 = some f)
    (ok : active m s = true) :
    ActiveState m 1 s ∧ ∃ i, m.instructions[s.pc]? = some i ∧ i.blockLabel = .pub := by
  simp only [active,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨wf,live⟩,safe⟩,fetch⟩ := ok
  obtain ⟨well,empty⟩ := formed wf
  split at fetch
  · contradiction
  · rename_i i found
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fetch
    have id : activeFunctionId 1 s.callStack = 1 := by rw [empty]; rfl
    exact ⟨⟨well,live,safe,existsFn,by rwa [id],⟨i,found,fetch.1.trans id.symm⟩,
      by rw [empty]; trivial⟩,i,found,fetch.2⟩

def finishes (m : SemanticProgram) (n : Nat) : Bool :=
  let atStep := fun k => (runPrefix m k (initial m)).state
  let last := atStep n
  let result := atStep (n+1)
  (List.range (n+1)).all (fun k => active m (atStep k)) &&
    (match m.instructions[last.pc]? with
     | some i => decide (i.op = .output)
     | none => false) &&
    shape m result && result.halted && !result.trapped

def check (m : SemanticProgram) : Bool :=
  match functionById? m 1 with
  | none => false
  | some f => f.firstInstruction.toNat == 0 && (List.range 64).any (finishes m)

structure Realized (m : SemanticProgram) : Prop where
  entry : RootEntryState m 1 (initial m)
  cut : VerifiedPublicCutPoint m 1 (initial m)
  publicLow : PublicLowEquivalent m (initial m) (initial m)
  ctLow : SecretCTLowEquivalent m (initial m) (initial m)
  aligned : ∀ n, ReleaseAlignedRaw m n (initial m) (initial m)
  completed : ∃ n, 0 < n ∧ n ≤ 64 ∧
    SuccessfulExecution m 1 n (initial m) (runPrefix m n (initial m)) ∧
    ∀ b ≥ n, SuccessfulRun m 1 b (initial m) (runPrefix m n (initial m))

theorem release_self (m n s) : ReleaseAlignedRaw m n s s := by
  induction n generalizing s with
  | zero => trivial
  | succ _ ih => exact ⟨rfl,ih _⟩

theorem realized {m} (ok : check m = true) : Realized m := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i fn found
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at ok
  obtain ⟨zero,n,small,done⟩ := ok
  have start : RootEntryState m 1 (initial m) :=
    ⟨rfl,rfl,rfl,fn,found,zero.symm⟩
  simp only [finishes,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range] at done
  obtain ⟨⟨⟨⟨path,last⟩,wf⟩,halt⟩,safe⟩ := done
  have atStep := fun k h => activity ⟨fn,found⟩ (path k h)
  obtain ⟨live,visible⟩ := atStep 0 (Nat.zero_lt_succ _)
  obtain ⟨well,empty⟩ := formed wf
  have before := path n (Nat.lt_succ_self _)
  simp only [active,Bool.and_eq_true] at before
  have noFrames := (formed before.1.1.1).2
  have completed : SuccessfulExecution m 1 (n+1) (initial m)
      (runPrefix m (n+1) (initial m)) := by
    refine ⟨rfl,Nat.zero_lt_succ _,fun k h => (atStep k h).1,well,halt,safe,empty,
      noFrames,?_⟩
    split at last
    · rename_i i h
      exact ⟨i,h,.inl (of_decide_eq_true last)⟩
    · contradiction
  refine ⟨start,⟨⟨initial m,0,[],start,live.wellFormed,rfl⟩,live,visible⟩,?_,?_,
    fun n => release_self m n _,n+1,by omega,by omega,completed,
    fun _ le => .completes le completed⟩
  · simp [PublicLowEquivalent,CallStackPublicEquivalent,PublicDataEquivalent,
      PublicExternalEquivalent,PublicActorEquivalent,PublicAggregateEquivalent,initial]
  · simp [SecretCTLowEquivalent,CallStackSecretCTEquivalent,SecretCTAggregateEquivalent,
      SecretCTActorEquivalent,initial]

end Functional.Wasm.Witness
