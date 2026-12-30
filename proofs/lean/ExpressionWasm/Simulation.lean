import ExpressionWasm.Typing

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Expressions (bound)
open ExpressionTyped (duration fee steps cap instanceAt terminal limit stabilized)

def cut (t : Guest) (xs : Array UInt8) (b k i : Nat) :=
  atOp (reference t).meter (trace t xs b k) i

def explained (t : Guest) (xs : Array UInt8) (b : Nat) (w : Store) : Prop :=
  ∃ k i, w = memory (cut t xs b k i).world

def time (t : Guest) (xs : Array UInt8) (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => time t xs b k + ticks (reference t).meter (layout t) (trace t xs b k)

def machine (t : Guest) (xs : Array UInt8) (b : Nat) := beginAt (body t) xs b
def run (t xs b n) := walk n (machine t xs b)
def finishTime (t xs b) := time t xs b (duration t xs b)
def lastState (t xs b) := trace t xs b (duration t xs b)
def final (t xs b) := project (reference t).meter (layout t) (lastState t xs b)

theorem next_state (t xs b k) :
    trace t xs b (k+1) = tick (reference t).meter false (trace t xs b k) := by
  unfold trace
  rw [run_more]
  rfl

theorem zero_cut (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b k) : cut t xs b k 0 = trace t xs b k := by
  have h := (ExpressionCompiler.no_fault (instanceAt t hx) b k 0).1
  change (atOp (reference t).meter (trace t xs b k) 0).phase ≠ .invalid at h
  unfold cut atOp
  repeat' first | rfl | split
  simp [atOp, *,invalid] at h

theorem prepared (t) {xs : Array UInt8} (hx : xs.size ≤ bound)
    (b k i : Nat) : Ready (explained t xs b) (cut t xs b k i) := by
  have hp := ExpressionCompiler.no_fault (instanceAt t hx) b k i
  exact ⟨⟨k,i,rfl⟩,(BufferCore.protected_world hx (all_cuts _ _ _ _ _)).limit,
    fun h => h.elim hp.1 hp.2⟩

theorem execution (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b k : Nat) :
    time t xs b k ≤ ceiling (reference t).meter*k ∧
      Span (explained t xs b) (time t xs b k) (machine t xs b)
        (project (reference t).meter (layout t) (trace t xs b k)) := by
  induction k with
  | zero =>
    rw [machine,entry (verified t)]
    refine ⟨Nat.zero_le _,rfl,fun i hi => ⟨0,0,?_⟩⟩
    have hz := Nat.eq_zero_of_le_zero hi
    rw [hz,walk,project,image_store,zero_cut t hx]
    rfl
  | succ k ih =>
    have endOk := prepared t hx b (k+1) 0
    rw [zero_cut t hx,next_state] at endOk
    have part := one_block (verified t) (trace t xs b k) (prepared t hx b k) endOk
    rw [time,next_state,Nat.mul_succ]
    exact ⟨Nat.add_le_add ih.1 part.1,ih.2.join part.2⟩

-- Exact number of Wasm steps at an AIR operation boundary.
def stamp (t xs b k i) :=
  time t xs b k + elapsed (reference t).meter (trace t xs b k) i

theorem stamped (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b k i : Nat) :
    time t xs b k ≤ stamp t xs b k i ∧ stamp t xs b k i ≤ time t xs b (k+1) ∧
    (run t xs b (stamp t xs b k i)).store = memory (cut t xs b k i).world := by
  obtain ⟨lim,eq⟩ := reverse_block (verified t) _ (prepared t hx b k) i
  exact ⟨Nat.le_add_right ..,by rw [time]; exact Nat.add_le_add_left lim _,
    by rw [run,stamp,compose,(execution t hx b k).2.1]; exact eq⟩

theorem reverse_cut (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b k i : Nat) :
    ∃ u, time t xs b k ≤ u ∧ u ≤ time t xs b (k+1) ∧
      (run t xs b u).store = memory (cut t xs b k i).world := by
  exact ⟨_,stamped t hx b k i⟩

theorem complete (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b) :
    run t xs b (finishTime t xs b) = final t xs b :=
  (execution t hx b _).2.1

theorem ended (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b) :
    Ended (lastState t xs b) := (limit t hx b _).mpr (Nat.le_refl _)

theorem stable_final (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n) :
    walk n (final t xs b) = final t xs b := by
  have done := ended t hx b
  unfold final project image
  split <;> first | exact halted .. | exact False.elim (done _ (by assumption))

theorem finite (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n)
    (late : finishTime t xs b ≤ n) : run t xs b n = final t xs b := by
  rw [←Nat.add_sub_of_le late,run,compose]
  rw [show walk (finishTime t xs b) (machine t xs b) = _ from complete t hx b]
  exact stable_final t hx b _

theorem prefixes (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n) :
    explained t xs b (run t xs b n).store := by
  rcases Nat.le_total n (finishTime t xs b) with le|le
  · exact (execution t hx b _).2.2 n le
  rw [finite t hx b n le,←complete t hx]
  exact (execution t hx b _).2.2 _ (Nat.le_refl _)

end ExpressionWasm
