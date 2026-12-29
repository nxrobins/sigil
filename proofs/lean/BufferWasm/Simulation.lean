import BufferWasm.Layouts
import BufferTyped.Profile

namespace BufferWasm
open BufferCore

def stateAt (t : Tool) (xs : Array UInt8) (b k : Nat) :=
  run t.program.meter false k (start xs b)

def cut (t : Tool) (xs : Array UInt8) (b k i : Nat) :=
  partialBlock t.program.meter (stateAt t xs b k) i

def explained (t : Tool) (xs : Array UInt8) (b : Nat) (w : Store) : Prop :=
  ∃ k i, w = memory (cut t xs b k i).world

def time (t : Tool) (xs : Array UInt8) (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => time t xs b k + ticks t.program.meter (layout t) (stateAt t xs b k)

def machine (t : Tool) (xs : Array UInt8) (b : Nat) := beginAt (body t) xs b

theorem next_state (t xs b k) :
    stateAt t xs b (k+1) = BufferCore.step t.program.meter false (stateAt t xs b k) := by
  unfold stateAt
  rw [BufferCore.compose]
  rfl

theorem zero_cut (t xs b k) : cut t xs b k 0 = stateAt t xs b k := by
  unfold cut partialBlock
  repeat' first | rfl | split

theorem prepared {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b k i : Nat) : Ready (explained t xs b) (cut t xs b k i) := by
  have hp := air.instructions xs hx b k i true
  exact ⟨⟨k,i,rfl⟩,hp.2.1.limit,hp.2.2⟩

theorem execution {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b k : Nat) :
    time t xs b k ≤ 96*k ∧ Span (explained t xs b) (time t xs b k) (machine t xs b)
      (project t.program.meter (layout t) (stateAt t xs b k)) := by
  induction k with
  | zero =>
    rw [machine,entry (verified t)]
    refine ⟨Nat.le_refl _,rfl,fun i hi => ⟨0,0,?_⟩⟩
    have hz := Nat.eq_zero_of_le_zero hi
    rw [hz,walk,project,image_store,zero_cut]
    rfl
  | succ k ih =>
    have final := prepared air hx b (k+1) 0
    rw [zero_cut,next_state] at final
    have segmentOk := one_block (verified t) (stateAt t xs b k) (prepared air hx b k) final
    rw [time,next_state]
    exact ⟨by omega,ih.2.join segmentOk.2⟩

theorem reverse_cut {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b k i : Nat) :
    ∃ u, time t xs b k ≤ u ∧ u ≤ time t xs b (k+1) ∧
      (walk u (machine t xs b)).store = memory (cut t xs b k i).world := by
  obtain ⟨m,lim,eq⟩ := reverse_block (verified t) _ (prepared air hx b k) i
  exact ⟨time t xs b k+m,Nat.le_add_right ..,by rw [time]; omega,
    by rw [compose,(execution air hx b k).2.1]; exact eq⟩

def finalResult (t : Tool) (xs : Array UInt8) (b : Nat) : Result :=
  if t.cost xs ≤ b then .returned (packed (t.ptr xs) xs.size) else .exhausted

def finalWorld (t : Tool) (xs : Array UInt8) (b : Nat) := (stateAt t xs b (t.clock xs)).world

theorem complete {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b : Nat) :
    walk (time t xs b (t.clock xs)) (machine t xs b) =
      .halt (finalResult t xs b) (memory (finalWorld t xs b)) := by
  rw [(execution air hx b (t.clock xs)).2.1]
  have result := air.execution xs hx b (t.clock xs) (Nat.le_refl _)
  simp only [project,image,finalWorld,stateAt,finalResult]
  dsimp only at result
  by_cases paid : t.cost xs ≤ b
  · rw [if_pos paid] at result ⊢
    obtain ⟨v,done,_,val,_,_,_⟩ := result
    have ptr := (bounds t xs hx).2.1
    have same : v = packed (t.ptr xs) xs.size :=
      BitVec.eq_of_toNat_eq (val.trans (packed_exact (by omega) hx).symm)
    rw [done,same]
  · rw [if_neg paid] at result ⊢
    rw [result.1]

theorem finite {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b n : Nat) (late : time t xs b (t.clock xs) ≤ n) :
    walk n (machine t xs b) =
      .halt (finalResult t xs b) (memory (finalWorld t xs b)) := by
  rw [←Nat.add_sub_of_le late,compose,complete air hx,halted]

theorem prefix_explained {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b n : Nat) : explained t xs b (walk n (machine t xs b)).store := by
  rcases Nat.le_total n (time t xs b (t.clock xs)) with early|late
  · exact (execution air hx b (t.clock xs)).2.2 n early
  rw [finite air hx b n late]
  exact ⟨t.clock xs,0,by rw [zero_cut]; rfl⟩

end BufferWasm
