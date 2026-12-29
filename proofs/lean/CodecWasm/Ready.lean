import CodecWasm.Blocks

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)
open Codec.Typed (schedule endpoint pointer)
open Codec.Loops (Closed cut_aligned never_failed)

def runAt (t : Tool) (xs : Array Byte) (b k : Nat) := reached t xs b k
def stopAt (t : Tool) (xs : Array Byte) (b : Nat) := reached t xs b (schedule t xs).ticks
def point (t : Tool) (xs : Array Byte) (b k i : Nat) := before t (runAt t xs b k) i
def explains (t : Tool) (xs : Array Byte) (b : Nat) (w : Store) :=
  ∃ k i, w = memory (point t xs b k i).world

theorem origin (t xs b k) : point t xs b k 0 = runAt t xs b k := by
  unfold point before cut
  repeat' first | rfl | split

theorem future (t xs b k) : runAt t xs b (k+1) = next t (runAt t xs b k) := by
  unfold runAt reached next
  generalize begin xs b = s
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih _

theorem terminal {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b : Nat) :
    (stopAt t xs b).phase = .done (pointer t xs) ∨ (stopAt t xs b).phase = .exhausted := by
  have h := endpoint t b hx
  by_cases ok : (schedule t xs).fee ≤ b
  · exact .inl (h.full ok).2.1
  exact .inr (h.short (by omega)).1

theorem validPointer {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) :
    1024 + xs.size + (t.compute xs.toList).length ≤ 65536 ∧ pointer t xs < 2^63 := by
  have size := Codec.capacity t xs.toList (by simpa)
  simp only [Array.length_toList] at size
  unfold pointer Codec.Loops.packed
  omega

theorem fits_at {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b k : Nat) :
    ReturnFits (runAt t xs b k) := by
  have closed : Closed (stopAt t xs b) := by
    intro i
    rcases terminal hx b with a|a <;> rw [a] <;> simp
  have eq := cut_aligned t xs b k 0 _ closed
  change Codec.Loops.Align (point t xs b k 0) (stopAt t xs b) at eq
  rw [origin] at eq
  intro n done
  have same := eq.stopped (by intro i; rw [done]; simp)
  have h : (stopAt t xs b).phase = .done n := by rw [same]; exact done
  rcases terminal hx b with a|a <;> rw [a] at h
  · cases h
    have := validPointer hx
    omega
  contradiction

theorem prepared {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b k i : Nat) :
    Ready (explains t xs b) (point t xs b k i) := by
  have safe : Allowed t xs b (point t xs b k i).world := every_prefix ..
  have endPhase := terminal hx b
  have clean := never_failed (t := t) (xs := xs) (b := b) (n := (schedule t xs).ticks)
    (endPhase.imp_left fun h => ⟨_,h⟩) k i
  refine ⟨⟨k,i,rfl⟩,⟨?_,?_⟩,clean.1,clean.2.1⟩
  · rw [Codec.Air.Store.base,safe.1]
    have := validPointer hx
    omega
  intro ys eq
  rw [Codec.Air.Store.base,safe.1]
  exact safe.2.2.1 _ eq

end CodecWasm
