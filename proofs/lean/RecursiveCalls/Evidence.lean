import RecursiveCalls.Check
import RecursiveCalls.Public

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Bytes Byte)

-- This exact endpoint has eleven ordered sections, including two
-- independent typed captures and three complete function tables.
abbrev Rows := List (List Nat)

def unmetered := [(code 0).words 1,(code 1).words 1,mainFn.words 2]
def metered := [(code 0).meter.words 1,(code 1).meter.words 1,mainFn.meter.words 2]
def expected : Rows := [syntaxWords,syntaxWords] ++ unmetered ++ unmetered ++ metered

def exactImage (raw : Rows) := decide (raw = expected)

inductive Level where
  | typed | desugared | air0 | air1 | air2

-- Singleton-language decoder. Unsupported sections have no denotation.
def denote (raw : Rows) (l : Level) (xs : Bytes) (s : Ledger) : Option Observation :=
  if xs.length > 4096 then none else
  match l with
  | .typed => if raw[0]? = some syntaxWords then some (sourceRun xs s) else none
  | .desugared => if raw[1]? = some syntaxWords then some (sourceRun xs s) else none
  | .air0 => if (raw.drop 2).take 3 = unmetered then some (airRun xs s) else none
  | .air1 => if (raw.drop 5).take 3 = unmetered then some (airRun xs s) else none
  | .air2 => if raw.drop 8 = metered then some (paidRun xs s) else none

structure Evidence (raw : Rows) : Prop where
  sections : raw = expected
  valid : certify parity ranks = true
  meters : parseFn mainFn.meter = some mainFn
  run : ∀ l xs s, denote raw l xs s =
    if xs.length ≤ 4096 then some (predict xs s) else none
  reads : ∀ l xs s o, denote raw l xs s = some o → o.read = readFirst xs
  exact : ∀ l xs s o, denote raw l xs s = some o →
    ∀ y t, o.outcome = .ok y t ↔
      cost xs ≤ s.left ∧ y = (promise xs).value ∧ t = advance s (promise xs).events
  reject : ∀ l xs s o, denote raw l xs s = some o → s.left < cost xs →
    Refusal (promise xs).events s o.outcome
  output : ∀ l xs s o, denote raw l xs s = some o →
    visible xs o.outcome = if cost xs ≤ s.left then some (payload xs) else none

theorem stage {raw} (ok : exactImage raw = true) (l xs s) :
    denote raw l xs s = if xs.length ≤ 4096 then some (predict xs s) else none := by
  have eq : raw = expected := of_decide_eq_true ok
  subst raw
  by_cases h : xs.length ≤ 4096
  · rw [denote.eq_def,if_neg (Nat.not_lt.mpr h),if_pos h]
    obtain ⟨t,a,w⟩ := all_stages h s
    cases l <;> simp only [t,a,w] <;> rfl
  rw [denote.eq_def,if_pos (by omega),if_neg h]

theorem transfer {raw} (ok : exactImage raw = true) {l xs s o}
    (h : denote raw l xs s = some o) : xs.length ≤ 4096 ∧ paidRun xs s = o := by
  rw [stage ok] at h
  split at h
  · rename_i bound
    exact ⟨bound,(all_stages bound s).2.2.trans (Option.some.inj h)⟩
  contradiction

theorem sound {raw} (ok : exactImage raw = true) : Evidence raw := by
  refine ⟨of_decide_eq_true ok,certified,by decide +kernel,stage ok,?_,?_,?_,?_⟩
  · intro l xs s o h
    obtain ⟨bound,rfl⟩ := transfer ok h
    exact (audit bound s).1
  · intro l xs s o h
    obtain ⟨bound,rfl⟩ := transfer ok h
    exact (audit bound s).2.1
  · intro l xs s o h
    obtain ⟨bound,rfl⟩ := transfer ok h
    exact (audit bound s).2.2
  · intro l xs s o h
    obtain ⟨bound,rfl⟩ := transfer ok h
    exact public_result bound s
end RecursiveCalls
