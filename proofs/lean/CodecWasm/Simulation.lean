import CodecWasm.Ready

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)
open Codec.Typed (schedule endpoint pointer)

def machine (t : Tool) := beginAt (candidate t).main

abbrev trace (t : Tool) (xs : Array Byte) (b n : Nat) :=
  walk (callee t) n (machine t xs b)

theorem at_block {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b k : Nat) :
    ∃ n ≤ limit t * k, Span (callee t) (explains t xs b) n (machine t xs b)
      (projectAt t (runAt t xs b k)) := by
  induction k with
  | zero =>
    rw [machine,start (checked t)]
    refine ⟨0,Nat.zero_le _,rfl,fun i hi => ⟨0,0,?_⟩⟩
    rw [Nat.eq_zero_of_le_zero hi,walk,project,image_store,origin]
    rfl
  | succ k ih =>
    have ok := prepared hx b (k+1) 0
    have endOk := fits_at hx b (k+1)
    rw [origin,future] at ok
    rw [future] at endOk
    obtain ⟨n,bn,left⟩ := ih
    obtain ⟨m,bm,right,_⟩ := one_block t _ (prepared hx b k) ok endOk
    rw [future,Nat.mul_succ]
    exact ⟨n+m,Nat.add_le_add bn bm,left.join right⟩

theorem reverse_cut {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b k i : Nat) :
    ∃ n ≤ limit t * (k+1), (trace t xs b n).store = memory (point t xs b k i).world := by
  have ok := prepared hx b (k+1) 0
  have endOk := fits_at hx b (k+1)
  rw [origin,future] at ok
  rw [future] at endOk
  obtain ⟨n,bn,left⟩ := at_block hx b k
  obtain ⟨m,bm,_,all⟩ := one_block t _ (prepared hx b k) ok endOk
  obtain ⟨q,bq,eq⟩ := all i
  exact ⟨n+q,by rw [Nat.mul_succ]; omega,by rw [trace,compose,left.1]; exact eq⟩

def finalResult (t : Tool) (xs : Array Byte) (b : Nat) :=
  if (schedule t xs).fee ≤ b then Result.returned (word (pointer t xs)) else .exhausted

def lastStore (t : Tool) (xs : Array Byte) (b : Nat) := memory (stopAt t xs b).world

def bound (t : Tool) (xs : Array Byte) := limit t * (schedule t xs).ticks

theorem halts {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b : Nat) :
    ∃ n ≤ bound t xs, Span (callee t) (explains t xs b) n (machine t xs b)
      (.halt (finalResult t xs b) (lastStore t xs b)) := by
  obtain ⟨n,le,done⟩ := at_block hx b (schedule t xs).ticks
  refine ⟨n,le,?_⟩
  have h := endpoint t b hx
  unfold projectAt project image runAt at done
  unfold finalResult lastStore stopAt
  split
  · rename_i e
    rw [(h.full e).2.1] at done
    exact done
  rename_i e
  rw [(h.short (by omega)).1] at done
  exact done

theorem finite {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b n : Nat)
    (late : bound t xs ≤ n) :
    trace t xs b n = .halt (finalResult t xs b) (lastStore t xs b) := by
  obtain ⟨m,le,eq,_⟩ := halts hx b
  rw [trace,←Nat.add_sub_of_le (Nat.le_trans le late),compose,eq,halted]

theorem prefixes {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b n : Nat) :
    explains t xs b (trace t xs b n).store := by
  obtain ⟨m,_,eq,follows⟩ := halts hx b
  rcases Nat.le_total n m with a|a
  · exact follows n a
  rw [trace,←Nat.add_sub_of_le a,compose,eq,halted]
  exact ⟨(schedule t xs).ticks,0,by rw [origin]; rfl⟩

theorem unique {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit)
    {b n z w} (done : trace t xs b n = .halt z w) :
    z = finalResult t xs b ∧ w = lastStore t xs b := by
  have endEq := finite hx b (n+bound t xs) (Nat.le_add_left ..)
  unfold trace at done endEq
  rw [compose,done,halted] at endEq
  exact VM.halt.inj endEq

end CodecWasm
