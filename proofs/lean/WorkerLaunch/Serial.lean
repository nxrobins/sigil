import WorkerLaunch.Clock

namespace WorkerLaunch
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess
open WorkerStartup

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A ticket names one invocation. 'closed' occurs after destroying the
    configured Command, before letting another thread acquire. 'outside'
    is the marker after release, which may overlap other launches. -/
inductive Mark where
  | entered (id : Nat)
  | closed (id : Nat)
  | outside (id : Nat)
deriving DecidableEq, Repr

def advance (held : Option Nat) : Mark → Option (Option Nat)
  | .entered id => if held.isNone then some (some id) else none
  | .closed id => if held = some id then some none else none
  | .outside id => if held = some id then none else some held

def replay : Option Nat → List Mark → Option (Option Nat)
  | h, [] => some h
  | h, e :: es => (advance h e).bind fun j => replay j es

theorem split_log (h xs ys) :
    replay h (xs ++ ys) = (replay h xs).bind fun j => replay j ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons m ms ih => simp only [List.cons_append,replay,ih,Option.bind_assoc]

theorem prefix_ok {xs ys h} (ok : replay none ys = some h) (pre : xs <+: ys) :
    ∃ j, replay none xs = some j := by
  obtain ⟨zs,rfl⟩ := pre
  rw [split_log] at ok
  cases e : replay none xs with
  | none => simp [e] at ok
  | some j => exact ⟨_,rfl⟩

theorem live {i xs h} (ok : replay (some i) xs = some h) (mem : Mark.closed i ∉ xs) :
    h = some i ∧ ∀ e ∈ xs, ∃ j, e = .outside j ∧ j ≠ i := by
  induction xs with
  | nil => simp [replay] at *
           exact ok.symm
  | cons m ms ih =>
    rw [replay] at ok
    simp only [List.mem_cons,not_or] at mem
    cases m with
    | entered j => simp [advance] at ok
    | closed j =>
      have ne : i ≠ j := by simpa using mem.1
      simp [advance,ne] at ok
    | outside j =>
      by_cases hj : i = j
      · simp [advance,hj] at ok
      simp [advance,hj] at ok
      obtain ⟨same,rest⟩ := ih ok mem.2
      exact ⟨same,fun e he => (List.mem_cons.mp he).elim
        (fun eq => ⟨_,eq,Ne.symm hj⟩) (rest e)⟩

theorem exclusive {i j xs ys zs h}
    (ok : replay none (xs ++ [.entered i] ++ ys ++ [.entered j] ++ zs) = some h) :
    Mark.closed i ∈ ys := by
  by_contra absent
  simp only [List.append_assoc,List.cons_append,List.nil_append] at ok
  rw [split_log] at ok
  cases a : replay none xs with
  | none => simp [a] at ok
  | some s =>
    cases s with
    | some k => simp [a,replay,advance] at ok
    | none =>
      simp only [a,Option.bind_some,replay,advance,Option.isNone_none,if_true] at ok
      rw [split_log] at ok
      cases b : replay (some i) ys with
      | none => simp [b] at ok
      | some t => simp [b,(live b absent).1,replay,advance] at ok

theorem overlap :
    replay none [.entered 0,.closed 0,.entered 1,.outside 0,.closed 1,.outside 1] =
      some none ∧ replay none [.entered 0,.entered 1] = none ∧
      replay none [.entered 0,.closed 1] = none ∧
      replay none [.entered 0,.outside 0] = none := by decide

end WorkerLaunch
