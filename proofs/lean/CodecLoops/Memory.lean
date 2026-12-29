import CodecLoops.Prefix

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Replay allocation and stores from the event history, newest first.
def image (base : Nat) : List Event → Option (Array (Option Byte))
  | [] => none
  | .alloc _ n :: _ => some (Array.replicate n none)
  | .write p x :: prior =>
    (image base prior).map (fun buf => buf.setIfInBounds (p-base) (some x))
  | _ :: prior => image base prior

def faithful (s : State) := s.world.output = image s.world.base s.world.log

theorem charge_ok {s} (good : faithful s) : faithful (charge s) := by
  unfold charge
  split
  · split <;> exact good
  exact good

theorem write_ok {s : State} (good : faithful s) {ys : Array (Option Byte)}
    (eq : s.world.output = some ys) (p : Nat) (x : Byte) :
    faithful {s with
      world.output := some (ys.setIfInBounds (p-s.world.base) (some x))
      world.log := .write p x :: s.world.log} := by
  change some _ = image s.world.base (.write p x :: s.world.log)
  rw [image,←show s.world.output = image s.world.base s.world.log from good,eq]
  rfl

theorem memory_op {s : State} (good : faithful s) (call : Target) (o : Op) :
    faithful (perform call false s o) := by
  change faithful (act call s o)
  unfold act
  split
  · dsimp only
    split
    · exact charge_ok good
    · repeat' first | exact good | split
    · repeat' first | exact good | split | rfl
    · repeat' first | exact good | split
    · split
      · split
        · exact write_ok good ‹_› _ _
        exact good
      exact good
    · split <;> exact good
  exact good

theorem memory_ops (call : Target) (ops : List Op) (s : State) (good : faithful s) :
    faithful (ops.foldl (perform call false) s) := by
  induction ops generalizing s with
  | nil => exact good
  | cons _ _ ih => exact ih _ (memory_op good call _)

theorem memory_term {s : State} (good : faithful s) (e : Exit) : faithful (finish s e) := by
  unfold finish
  repeat' first | exact good | split

theorem memory_step (call : Target) (p : Fn) {s : State} (good : faithful s) :
    faithful (step call false p s) := by
  unfold step
  split <;> try exact good
  split <;> try exact good
  exact memory_term (memory_ops call _ s good) _

theorem memory_run (call : Target) (p : Fn) (k : Nat) (s : State) (good : faithful s) :
    faithful (run call false p k s) := by
  induction k generalizing s with
  | zero => exact good
  | succ k ih => exact ih _ (memory_step call p good)

theorem memory_prefix (t : Tool) (xs : Array Byte) (b k i : Nat) :
    let s := cut (real t) (entry t).meter (reached t xs b k) i
    s.world.output = image (1024+xs.size) s.world.log := by
  let s := cut (real t) (entry t).meter (reached t xs b k) i
  have input : s.world.input = xs := (every_prefix t xs b k i).1
  change s.world.output = image (1024+xs.size) s.world.log
  rw [←input]
  change faithful s
  have h : faithful (reached t xs b k) := memory_run _ _ _ _ rfl
  unfold s cut
  split <;> try exact h
  split <;> try exact h
  exact memory_ops _ _ _ h

theorem memory_refused {t xs k high low} (le : low ≤ high)
    (due : low < spent (reached t xs high k).world.log) :
    let s := reached t xs high k
    let u := reached t xs low k
    u.phase = .exhausted ∧ readResult u = none ∧
    u.world.output = image (1024+xs.size) (strip (spent s.world.log-low) s.world.log) := by
  obtain ⟨p,_,h⟩ := first_unpaid t xs k high low le due
  refine ⟨p,by simp [readResult,p],?_⟩
  have m := memory_prefix t xs low k 0
  simp only [cut,p] at m
  rw [h] at m
  exact m

end Codec.Loops
