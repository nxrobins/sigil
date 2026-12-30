import WorkerRead.Service

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- This projection contains no response byte. It is private test
    metadata and is not an input to the admission decision. -/
structure Summary where
  size : Nat
  counts : Counts
  stop : Stop
deriving DecidableEq

def diagnostic (r : Record) : Summary :=
  ⟨r.snapshot.buf.length,r.snapshot.counts,r.snapshot.reason⟩

def Counts.le (a b : Counts) : Prop :=
  a.chunks ≤ b.chunks ∧ a.interrupts ≤ b.interrupts ∧ a.sleeps ≤ b.sleeps

theorem tally_append (xs ys : List Read) (c : Counts) :
    tally c (xs ++ ys) = tally (tally c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons r rs ih => exact ih _

theorem monotone (xs : List Read) (c : Counts) : c.le (tally c xs) := by
  induction xs generalizing c with
  | nil => simp [Counts.le,tally]
  | cons r rs ih =>
    have p := ih (tick c r.part)
    rw [tally]
    cases h : r.part <;> simp [Counts.le,h,tick] at p ⊢ <;> omega

theorem chunks_fit (xs : List Read) (c : Counts) :
    (tally c xs).chunks ≤ c.chunks + (bytesOf xs).length ∧
      ((tally c xs).chunks = c.chunks ↔ bytesOf xs = []) := by
  induction xs generalizing c with
  | nil => simp [tally,bytesOf,collect]
  | cons r rs ih =>
    have p := ih (tick c r.part)
    have q := (monotone rs (tick c r.part)).1
    rw [bytes_cons,tally]
    cases h : r.part <;> simp [Read.attempt,h,tick] at p q ⊢ <;> omega

/-- A late attempt is never executed. For a timely sentinel overrun
    include the last, rejected read and only the space available to it.
    No later action can change the counts. -/
theorem accounted (xs : List Read) (s : Snapshot) (init : s.reason = .waiting)
    (size : s.buf.length ≤ 4148) :
    ∃ ys, ys <+: xs ∧ ahead ys ∧ (scan s xs).counts = tally s.counts ys ∧
      (scan s xs).buf = (s.buf ++ bytesOf ys).take 4149 ∧
      (∀ zs, zs <+: ys → (scan s zs).counts = tally s.counts zs) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨[],by simp,by simp [ahead],rfl,?_,?_⟩
    · simp [scan,bytesOf,collect,List.take_of_length_le (show s.buf.length ≤ 4149 by omega)]
    · simp
      rfl
  | cons a xs ih =>
    by_cases late : wall ≤ a.elapsed
    · have eq : step s a = {s with reason := .timeout} := by simp [step,init,late]
      rw [scan,eq,frozen (by simp)]
      refine ⟨[],by simp,by simp [ahead],rfl,?_,?_⟩
      · simp [bytesOf,collect,List.take_of_length_le (show s.buf.length ≤ 4149 by omega)]
      · simp
        rfl
    have early := Nat.lt_of_not_ge late
    have cnt : (step s a).counts = tick s.counts a.part := by
      simp only [step,init,ne_eq,not_true_eq_false,if_false,late]
      split <;> rfl
    have extend : ∀ ys, (∀ zs, zs <+: ys → (scan (step s a) zs).counts =
        tally (step s a).counts zs) →
        ∀ zs, zs <+: a::ys → (scan s zs).counts = tally s.counts zs := by
      intro ys ok zs hz
      cases zs with
      | nil => rfl
      | cons b bs =>
        obtain ⟨rfl,sub⟩ := List.cons_prefix_cons.mp hz
        rw [scan,ok bs sub,cnt,tally]
    by_cases big : (s.buf ++ a.attempt.bytes).length > 4148
    · have eq : step s a = ⟨(s.buf ++ a.attempt.bytes).take 4149,
          tick s.counts a.part,.overflow⟩ := by
        simp only [step,init,late,big,ne_eq,not_true_eq_false,if_false,if_true]
      refine ⟨[a],by simp,by simp [ahead,early],?_,?_,extend [] ?_⟩
      · rw [scan,eq,frozen (by simp)]
        rfl
      · rw [scan,eq,frozen (by simp)]
        simp [bytesOf,collect]
      · simp
        rfl
    have eq : step s a = ⟨s.buf ++ a.attempt.bytes,tick s.counts a.part,.waiting⟩ := by
      simp only [step,init,late,big,ne_eq,not_true_eq_false,if_false]
    obtain ⟨ys,pre,fast,count,buf,all⟩ := ih (step s a) (by rw [eq])
      (by rw [eq]; exact Nat.le_of_not_gt big)
    refine ⟨a::ys,List.cons_prefix_cons.mpr ⟨rfl,pre⟩,?_,?_,?_,extend _ all⟩
    · simpa [ahead,early] using fast
    · rw [scan,count,cnt,tally]
    · rw [scan,buf,eq,bytes_cons,List.append_assoc]

theorem chunk_bound (rs : List Read) (s : Snapshot) (ok : Safe s)
    (small : s.counts.chunks ≤ s.buf.length) :
    (scan s rs).counts.chunks ≤ (scan s rs).buf.length := by
  induction rs generalizing s with
  | nil => exact small
  | cons a rest ih =>
    rw [scan]
    apply ih (step s a) (safe_step ok a)
    by_cases init : s.reason = .waiting
    · have space : s.buf.length ≤ 4148 := by simpa [Safe,init] using ok
      simp only [step,init,ne_eq,not_true_eq_false,if_false]
      split_ifs <;> cases tag : a.part <;> simp [tick,Read.attempt,tag] <;> omega
    · simpa [step,init] using small

theorem count_limit (r : Record) :
    (diagnostic r).counts.chunks ≤ (diagnostic r).size := by
  have bound := chunk_bound r.reads {} (by simp [Safe]) (by decide)
  unfold diagnostic Record.snapshot stop
  split <;> exact bound

theorem retained (r : Record) :
    let d := diagnostic r
    let ys := r.reads.take d.counts.total
    d.counts.total ≤ r.reads.length ∧ ahead ys ∧ d.counts = tally {} ys ∧
    r.snapshot.buf = (bytesOf ys).take 4149 ∧
    (d.counts.chunks = 0 ↔ d.size = 0) := by
  obtain ⟨ys,pre,fast,count,buf,_⟩ := accounted r.reads {} rfl (by decide)
  have fixed : r.snapshot.counts = tally {} ys ∧
      r.snapshot.buf = (bytesOf ys).take 4149 := by
    unfold Record.snapshot stop
    split <;> exact ⟨count,buf⟩
  have total : (diagnostic r).counts.total = ys.length := by
    simp only [diagnostic,fixed.1,total_tally]
    exact Nat.zero_add _
  have take : r.reads.take ys.length = ys := by
    obtain ⟨rest,eq⟩ := pre
    rw [← eq,List.take_left]
  dsimp only
  rw [total,take]
  refine ⟨pre.length_le,fast,fixed.1,fixed.2,?_⟩
  have z := (chunks_fit ys {}).2
  simp [diagnostic,fixed.1,fixed.2] at z ⊢
  exact z

end WorkerRead
