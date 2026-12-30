import Expressions.Evidence

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

-- Check a particular input with a proposed exact cooperative charge.
-- The clock is just an upper bound and is independent of that charge.
def trace (g : Guest) (xs : Array UInt8) (b n : Nat) :=
  runAt (reference g).meter false n (start xs b)

def confirms (g : Guest) (xs : Array UInt8) (fuel n : Nat) : Bool :=
  let endState := trace g xs fuel n
  decide (xs.size ≤ bound ∧ endState.world.fuel = 0 ∧
    readBack endState = some (spec g xs))

theorem trace_cost (g : Guest) (xs : Array UInt8) {b k : Nat} (le : b ≤ k) (n) :
    Coupled (k-b) (trace g xs k n) (trace g xs b n) := by
  have init : Coupled (k-b) (start xs k) (start xs b) := by
    simp [Coupled,reduced,start,World.start,show k-(k-b) = b by omega]
  exact run_cost init _ n

theorem stops {s : State} {xs} (yes : readBack s = some xs) : Ended s := by
  intro k eq
  simp [readBack,eq] at yes

theorem done_later {g xs b n} (h : Ended (trace g xs b n)) (extra : Nat) :
    trace g xs b (n+extra) = trace g xs b n := by
  unfold trace
  rw [run_more]
  exact stable h _

structure Instance (g : Guest) (xs : Array UInt8) (fee n : Nat) : Prop where
  inDomain : xs.size ≤ bound
  result : ∀ b i, (∃ u, readBack (trace g xs b i) = some u) → fee ≤ b
  funded : ∀ b, fee ≤ b → ∀ k,
    trace g xs b (n+k) = trace g xs b n ∧
    trace g xs fee n = reduced (b-fee) (trace g xs b n) ∧
    (trace g xs b n).world.fuel = b-fee ∧ readBack (trace g xs b n) = some (spec g xs)
  short : ∀ b, b < fee → ∀ k,
    let last := trace g xs b (n+k)
    last.phase = .refused ∧ last.world.fuel = 0 ∧
      last.world.log = .refused :: strip (fee-b) (trace g xs fee n).world.log
  visible : ∀ b ys, (∃ i, readBack (trace g xs b i) = some ys) ↔
    fee ≤ b ∧ ys = spec g xs

theorem confirmed {g xs fee n} (yes : confirms g xs fee n = true) :
    Instance g xs fee n := by
  unfold confirms at yes
  dsimp only at yes
  obtain ⟨size,zero,out⟩ := of_decide_eq_true yes
  have enough (b : Nat) (ge : fee ≤ b) :
      trace g xs fee n = reduced (b-fee) (trace g xs b n) ∧
      (trace g xs b n).world.fuel = b-fee ∧ readBack (trace g xs b n) = some (spec g xs) := by
    have h := trace_cost g xs ge n
    unfold Coupled at h
    split at h
    · rename_i paid
      rw [h] at zero out
      simp only [reduced] at zero
      exact ⟨h,by omega,out⟩
    · simp [readBack,h.1] at out
  have denied (b : Nat) (lt : b < fee) :
      (trace g xs b n).phase = .refused ∧ (trace g xs b n).world.fuel = 0 ∧
      (trace g xs b n).world.log = .refused :: strip (fee-b) (trace g xs fee n).world.log := by
    have h := trace_cost g xs (Nat.le_of_lt lt) n
    unfold Coupled at h
    rw [zero,if_neg (by omega),Nat.sub_zero] at h
    exact h
  have final (b) : Ended (trace g xs b n) := by
    by_cases ge : fee ≤ b
    · exact stops (enough b ge).2.2
    intro i
    rw [(denied b (by omega)).1]
    simp
  have any_time (b i ys) (h : readBack (trace g xs b i) = some ys) :
      fee ≤ b ∧ ys = spec g xs := by
    have eq := done_later (stops h) n
    rw [Nat.add_comm,done_later (final b)] at eq
    rw [←eq] at h
    by_cases ge : fee ≤ b
    · exact ⟨ge,Option.some.inj (h.symm.trans (enough b ge).2.2)⟩
    simp [readBack,(denied b (by omega)).1] at h
  refine ⟨size,?_,fun b ge k => ⟨done_later (final b) k,enough b ge⟩,?_,?_⟩
  · rintro b i ⟨ys,h⟩
    exact (any_time b i ys h).1
  · intro b lt k
    rw [done_later (final b)]
    exact denied b lt
  intro b ys
  constructor
  · rintro ⟨i,h⟩; exact any_time b i ys h
  rintro ⟨ge,rfl⟩
  exact ⟨n,(enough b ge).2.2⟩

end Air

end Expressions
