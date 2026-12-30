import ActorBatches.Guarantee

namespace ActorBatches
open ActorTransfer

/-- Unbounded sequences are a property of the mathematical protocol.
    Runtime evidence applies only to prefixes meeting the checked bounds. -/
def segment (f : Nat → Call) (i : Nat) : Nat → List Call
  | 0 => []
  | n+1 => segment f i n ++ [f (i+n)]

theorem segment_split (f i n) :
    segment f 0 (i+n) = segment f 0 i ++ segment f i n := by
  induction n with
  | zero => simp [segment]
  | succ n ih => simp [segment,ih]

def streamRun (f : Nat → Call) (i : Nat) := result (segment f 0 i)

/-- A single trajectory of states and histories extends at each step.
    The chosen workload may grow. Each accepted prefix has precisely
    the indicated state and receipts. -/
theorem coherent (f : Nat → Call) :
    streamRun f 0 = (origin,[]) ∧
    (∀ i, let r := streamRun f i
          let t := turn r.1 (f i)
          sound r.1 ∧ streamRun f (i+1) = (t.1,r.2 ++ [t.2])) ∧
    (∀ i n, (streamRun f i).2 <+: (streamRun f (i+n)).2) ∧
    (∀ i s p r, accepts s p (segment f 0 i) r = true →
      streamRun f i = (r.final,r.receipts) ∧ Invariant r) := by
  refine ⟨rfl,fun i => ⟨(compose born _).2.2,?_⟩,fun i n => ?_,fun i s p r h => ?_⟩
  · simp [streamRun,result,segment,append_history,historyOf]
  · simp only [streamRun,result,segment_split f i n,append_history]
    exact ⟨_,rfl⟩
  exact ⟨by rw [(checked.mp h).2.2];rfl,invariant h⟩

/-- For any starting point the service assumption supplies a finite
    continuation with k positive drains. This allows arbitrary posts,
    zero limits and recoverable or unrecoverable handler faults. -/
def Fair (f : Nat → Call) := ∀ i k, ∃ n, k ≤ opportunities (segment f i n)

theorem eventual {f} (fair : Fair f) (i) :
    ∃ n, (streamRun f i).1.queue <+:
      attempts ((streamRun f (i+n)).2.drop i) := by
  obtain ⟨n,more⟩ := fair i (streamRun f i).1.queue.length
  have h := compose born (segment f 0 i)
  have len : (segment f 0 i).length = i := by
    clear more h
    induction i with
    | zero => rfl
    | succ i ih => simp [segment,ih]
  have size := congrArg List.length h.2.1
  rw [List.length_map,len] at size
  refine ⟨n,?_⟩
  simp only [streamRun,result,origin,segment_split f i n,append_history]
  rw [List.drop_left' size]
  exact sufficient h.2.2 (List.prefix_refl _) more

end ActorBatches
