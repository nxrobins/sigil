import ResultWasm.Output
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- These judgments are offline research facts. A negative specimen can
-- match a translation while still failing the source-level contract.
def matchesImage (o v rows raw) :=
  recognizes o v rows && decide (raw = encode o v) && decide (decode o raw = some (bodies o v))

theorem exact_image {o v rows raw} :
    matchesImage o v rows raw = true ↔ rows = image o v ∧ raw = encode o v := by
  simp only [matchesImage,recognizes,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.left,fun h => ⟨h,by rw [h.2]; exact (roundtrip o v).1⟩⟩

theorem exclusive {o v rows raw u w other}
    (a : matchesImage o v rows raw = true) (b : matchesImage u w other raw = true) :
    o = u ∧ v = w ∧ rows = other := by
  obtain ⟨rfl,rfl⟩ := exact_image.mp a
  obtain ⟨rfl,same⟩ := exact_image.mp b
  have inj (x y : Order) (i j : Version) :
      encode x i = encode y j → x = y ∧ i = j := by
    cases x <;> cases y <;> cases i <;> cases j <;> decide +kernel
  obtain ⟨rfl,rfl⟩ := inj _ _ _ _ same
  exact ⟨rfl,rfl,rfl⟩

structure Simulation (o : Order) (v : Version) (xs : Input) (b m : Nat) (t : State) : Prop where
  run : Metered o v xs b m (start o v xs) (paid v xs b m) t (pending v xs b m)
  answer : publish xs t (pending v xs b m) = visible (predict v xs) b m
  returned : pending v xs b m = none →
    t = .returned (packed xs (predict v xs)) (finalMem v xs)
  trace : observed (paid v xs b m) = signals (settle b m (predict v xs).trace).committed
  first : pending v xs b m = (settle b m (predict v xs).trace).pending.map refused
  bytes : t.arena.data = heap (settle b m (predict v xs).trace).committed
  bump : t.arena.bump = 1024 + xs.length + size (settle b m (predict v xs).trace).committed
  page : t.arena.bump ≤ 65536
  charge : charged (observed (paid v xs b m)) = fuel (settle b m (predict v xs).trace).committed

theorem simulation (o v xs) (lim : xs.length ≤ 4096) (b m) : ∃ t, Simulation o v xs b m t := by
  obtain ⟨t,run,done⟩ := metering (execution o v xs lim) b m
  obtain ⟨trace,first⟩ := payment v xs b m
  obtain ⟨data,charge,amount⟩ := accounting (settle b m (predict v xs).trace).committed
  have updates := run.path.updates
  change t.arena.data = written (observed (paid v xs b m)) ∧
    t.arena.bump = 1024 + xs.length + reserved (observed (paid v xs b m)) at updates
  rw [trace,data,amount] at updates
  refine ⟨t,run,publishes _ _ _ _ _ lim done,done,trace,first,updates.1,updates.2,?_,by rw [trace,charge]⟩
  have bound := one_page xs v lim
  rw [heap_width] at bound
  obtain ⟨tail,full⟩ := prefix_of_run b m (predict v xs).trace
  rw [full,size_join] at bound
  omega

structure Checked (o : Order) (v : Version) (rows : Rows) (raw : Bytes) : Prop where
  binary : raw = encode o v
  grammar : Encoded o (bodies o v) raw
  decoded : decode o raw = some (bodies o v)
  typed : ∀ r, valid o v r = true
  imports : ∀ r i, i ∈ calls (program o v r).code → i < 8 → i = 0 ∨ i = 4
  entry : exported o "tool__tool_main" = some .entry
  initialization : ∀ xs a, Path o v xs (.live (beginFn o v .init []) [] a) [.quiet] (.initialized a)
  lowering : ∀ l (xs : Input), xs.length ≤ 4096 →
    denote o rows (.air l) xs = some (encodeAnswer xs (predict v xs))
  full : ∀ xs : Input, xs.length ≤ 4096 →
    Path o v xs (start o v xs) (schedule v xs)
      (.returned (packed xs (predict v xs)) (finalMem v xs))
  allBudgets : ∀ xs : Input, xs.length ≤ 4096 → ∀ b m, ∃ t, Simulation o v xs b m t

theorem sound {o v rows raw} (h : matchesImage o v rows raw = true) : Checked o v rows raw := by
  obtain ⟨same,rfl⟩ := exact_image.mp h
  refine ⟨rfl,grammar o v,(roundtrip o v).1,validation o v,fun _ _ => imports_only,
    (linkage o).1,init o v,?_,execution o v,simulation o v⟩
  intro l xs lim
  rw [denote,if_neg (by omega),selects.mpr same]
  exact execute v xs

def eligible (o rows raw saved) :=
  matchesImage o .aligned rows raw && verifies o rows saved

theorem eligible_iff {o rows raw saved} :
    eligible o rows raw saved = true ↔ rows = image o .aligned ∧
      raw = encode o .aligned ∧ saved = dependencies o .aligned := by
  simp only [eligible,Bool.and_eq_true,exact_image,verified_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem contract {o rows raw saved} (h : eligible o rows raw saved = true)
    (xs : Input) (lim : xs.length ≤ 4096) (b m : Nat) :
    ∃ t, Simulation o .aligned xs b m t ∧
      (∀ s, denote o rows s xs = some (encodeAnswer xs (typedRun xs))) ∧
      publish xs t (pending .aligned xs b m) =
        if (classify xs).credits ≤ b ∧ ResultLowering.need xs ≤ m then some (requested xs) else none := by
  obtain ⟨spec,pass⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨t,run⟩ := (sound spec).allBudgets xs lim b m
  exact ⟨t,run,fun s => (positive pass s xs lim).1,by
    rw [run.answer,supply,ResultLowering.space,corrected_output]⟩

theorem original {o rows raw} (h : matchesImage o .actual rows raw = true) :
    (∀ saved, eligible o rows raw saved = false) ∧
    ∀ xs : Input, 2 ≤ xs.length → xs.length ≤ 4096 → ∀ b m, ∃ t,
      Simulation o .actual xs b m t ∧ publish xs t (pending .actual xs b m) ≠ some (requested xs) := by
  refine ⟨fun saved => Bool.eq_false_iff.mpr fun pass =>
    different o ((exact_image.mp h).1.symm.trans (eligible_iff.mp pass).1),?_⟩
  intro xs long lim b m
  obtain ⟨t,run⟩ := (sound h).allBudgets xs lim b m
  refine ⟨t,run,?_⟩
  rw [run.answer]
  exact fun eq => differs_on_return long eq rfl

end ResultWasm
