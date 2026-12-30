import Codec.Programs

namespace Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem well_formed (t : Tool) :
    (helper t).wf 1 = true ∧ (entry t).wf 2 = true ∧ (helper t).meter = helper t := by
  cases t <;> decide +kernel

theorem checked (t : Tool) : implements t (helper t) = true := by
  cases t <;> decide +kernel

theorem summary_ok (t : Tool) (x : Nat) (pre : x < domain t) :
    invoke (helper t) x = some (summary t x) :=
  callee (checked t) _ pre

structure Stage where
  calleeWords : List Nat
  mainWords : List Nat
deriving DecidableEq, Repr

def stage (f g : Fn) : Stage := ⟨f.words 1,g.words 2⟩

structure Capture where
  a0 : Stage
  a1 : Stage
  a2 : Stage
deriving DecidableEq, Repr

def matchesCode (t : Tool) (c : Capture) :=
  let f := helper t
  let g := entry t
  decide (c.a0 = stage f g ∧ c.a1 = c.a0 ∧ c.a2 = stage f.meter g.meter) &&
    f.wf 1 && g.wf 2 && implements t f

structure Linked (t : Tool) (c : Capture) : Prop where
  a0 : c.a0 = stage (helper t) (entry t)
  a1 : c.a1 = c.a0
  a2 : c.a2 = stage (helper t) (entry t).meter
  helperTypes : (helper t).wf 1 = true
  mainTypes : (entry t).wf 2 = true
  result : ∀ x, x < domain t → invoke (helper t) x = some (summary t x)

theorem link {t c} (ok : matchesCode t c = true) : Linked t c := by
  simp only [matchesCode,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,b,d⟩,h⟩,m⟩,calls⟩ := ok
  rw [(well_formed t).2.2] at d
  exact ⟨a,b,d,h,m,callee calls⟩

theorem no_reuse {t c c'} (h : matchesCode t c = true) (changed : c ≠ c') :
    matchesCode t c' = false := by
  cases ok : matchesCode t c' with
  | false => rfl
  | true =>
    obtain ⟨a,b,d,_⟩ := link h
    obtain ⟨a',b',d',_⟩ := link ok
    cases c; cases c'
    simp_all

end Codec.Air
