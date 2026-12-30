import ResultWasm.Heap
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Limit where
  paid : Tape
  pending : Option Signal

def afford (b m : Nat) (e : Signal) := credits e ≤ b ∧ reservation e ≤ m
instance (b m e) : Decidable (afford b m e) := by unfold afford; infer_instance

def meter (b m : Nat) : Tape → Limit
  | [] => ⟨[],none⟩
  | e::q =>
    if afford b m e then
      let l := meter (b-credits e) (m-reservation e) q
      ⟨e::l.paid,l.pending⟩
    else ⟨[],some e⟩

def Limit.erase (l : Limit) : Limit := ⟨observed l.paid,l.pending⟩

theorem forget_quiet (b m s) : (meter b m s).erase = meter b m (observed s) := by
  induction s generalizing b m with
  | nil => rfl
  | cons e q ih =>
    by_cases silent : e = .quiet
    · subst e
      simpa [Limit.erase,meter,observed,afford,credits,reservation] using ih b m
    have seen : observed (e::q) = e :: observed q := by simp [observed,silent]
    rw [seen,meter,meter]
    split
    · rw [← ih]
      simp [Limit.erase,observed,silent]
    rfl

def refused : Event → Signal
  | .pay _ => .pay
  | .record .. => .alloc 12
  | .emit _ => .alloc 1
  | _ => .quiet

def convert (c : Cut) : Limit := ⟨signals c.committed,c.pending.map refused⟩

theorem expansion (b m q) : meter b m (signals q) = convert (settle b m q) := by
  induction q generalizing b m with
  | nil => rfl
  | cons e q ih =>
    rw [show signals (e::q) = expand e ++ signals q from rfl,settle]
    split
    · rename_i ok
      have reduce := ih (b-fee e) (m-width e)
      cases e <;> simp [fee,width,signals] at ok reduce ⊢ <;>
        simp [expand,meter,afford,credits,reservation,ok,reduce,convert,signals]
    · rename_i bad
      cases e <;> simp [fee,width] at bad <;>
        simp [expand,meter,afford,credits,reservation,bad,convert,signals,refused]

theorem alignment (v xs b m) :
    (meter b m (schedule v xs)).erase = convert (settle b m (predict v xs).trace) := by
  rw [forget_quiet,visible_ticks,expansion]

-- The pending instruction is excluded from paid. Refusal records its
-- request and the complete state before it would execute.
inductive Metered (o : Order) (v : Version) (xs : Input) :
    Nat → Nat → State → Tape → State → Option Signal → Prop where
  | done {b m w a} : Metered o v xs b m (.returned w a) [] (.returned w a) none
  | refuse {b m s e t} : Step o v xs s e t → ¬afford b m e →
      Metered o v xs b m s [] s (some e)
  | paid {b m s e t q u p} : Step o v xs s e t → afford b m e →
      Metered o v xs (b-credits e) (m-reservation e) t q u p →
      Metered o v xs b m s (e::q) u p

theorem metering {o v xs s q w a} (h : Path o v xs s q (.returned w a)) (b m) :
    ∃ t, Metered o v xs b m s (meter b m q).paid t (meter b m q).pending ∧
      ((meter b m q).pending = none → t = .returned w a) := by
  induction q generalizing s b m with
  | nil =>
    cases h
    exact ⟨_,.done,fun _ => rfl⟩
  | cons e q ih =>
    cases h with
    | cons first rest =>
      rw [meter]
      split
      · rename_i ok
        obtain ⟨t,run,last⟩ := ih rest (b-credits e) (m-reservation e)
        exact ⟨t,.paid first ok run,last⟩
      · rename_i bad
        exact ⟨s,.refuse first bad,by simp⟩

theorem stopped {o v xs w a e u} (h : Step o v xs (.returned w a) e u) : False := by
  cases h
  contradiction

theorem Metered.unique {o v xs b m s q t p r u z}
    (h : Metered o v xs b m s q t p) (g : Metered o v xs b m s r u z) :
    r = q ∧ u = t ∧ z = p := by
  induction h generalizing r u z with
  | done =>
    cases g with
    | done => exact ⟨rfl,rfl,rfl⟩
    | refuse step _ | paid step _ _ => exact (stopped step).elim
  | refuse step fail =>
    cases g with
    | done => exact (stopped step).elim
    | refuse other _ => exact ⟨rfl,rfl,congrArg some (deterministic other step).1⟩
    | paid other ok _ => exact (fail ((deterministic other step).1 ▸ ok)).elim
  | paid step ok _ ih =>
    cases g with
    | done => exact (stopped step).elim
    | refuse other bad => exact (bad ((deterministic step other).1 ▸ ok)).elim
    | paid other _ tail =>
      obtain ⟨rfl,rfl⟩ := deterministic step other
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

end ResultWasm
