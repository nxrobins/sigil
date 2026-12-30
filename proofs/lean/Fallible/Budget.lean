import Std

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive Site where
  | pair | digit | identity | record
  deriving DecidableEq, Repr

-- One allocation event commits a complete fresh object. Cuts are between
-- these events. An individual machine store is outside this abstraction.
inductive Event where
  | read (offset value : Nat)
  | pay (site : Site)
  | record (tag value : Nat)
  | tag (value : Nat)
  | field (value : Nat)
  | emit (value : Nat)
  deriving DecidableEq, Repr

abbrev Trace := List Event

def fee : Event → Nat
  | .pay _ => 1
  | _ => 0

def width : Event → Nat
  | .record .. => 12
  | .emit .. => 1
  | _ => 0

def fuel (q : Trace) := (q.map fee).sum
def size (q : Trace) := (q.map width).sum

theorem fuel_join (a b : Trace) : fuel (a ++ b) = fuel a + fuel b := by
  simp [fuel]

theorem size_join (a b : Trace) : size (a ++ b) = size a + size b := by
  simp [size]

structure Cut where
  committed : Trace
  pending : Option Event
  deriving DecidableEq, Repr

def settle (b m : Nat) : Trace → Cut
  | [] => ⟨[],none⟩
  | e::q =>
    if fee e ≤ b ∧ width e ≤ m then
      let t := settle (b - fee e) (m - width e) q
      ⟨e :: t.committed, t.pending⟩
    else ⟨[],some e⟩

def Fits (b m : Nat) (q : Trace) := fuel q ≤ b ∧ size q ≤ m

structure Ordered (b m : Nat) (q : Trace) (t : Cut) : Prop where
  affordable : Fits b m t.committed
  endRule : t.pending = none → t.committed = q
  first : ∀ e, t.pending = some e →
    (∃ rest, q = t.committed ++ e :: rest) ∧ ¬Fits b m (t.committed ++ [e])

theorem fits_cons {b m e q} :
    Fits b m (e::q) ↔ fee e ≤ b ∧ width e ≤ m ∧ Fits (b-fee e) (m-width e) q := by
  simp [Fits, fuel, size]
  omega

theorem ordered (b m q) : Ordered b m q (settle b m q) := by
  induction q generalizing b m with
  | nil =>
    exact ⟨by simp [settle,Fits,fuel,size],by simp [settle],by simp [settle]⟩
  | cons e q ih =>
    rw [settle]
    split
    · rename_i can
      have prev := ih (b-fee e) (m-width e)
      refine ⟨fits_cons.mpr ⟨can.1,can.2,prev.affordable⟩,?_,?_⟩
      · intro h
        exact congrArg (List.cons e) (prev.endRule h)
      intro x h
      obtain ⟨⟨r,hr⟩,bad⟩ := prev.first x h
      exact ⟨⟨r,congrArg (List.cons e) hr⟩,fun ok => bad (fits_cons.mp ok).2.2⟩
    · rename_i cannot
      refine ⟨by simp [Fits,fuel,size], by simp, ?_⟩
      intro x hx
      cases Option.some.inj hx
      exact ⟨⟨q,rfl⟩,fun fit => cannot ⟨(fits_cons.mp fit).1,(fits_cons.mp fit).2.1⟩⟩

theorem completed (b m q) : (settle b m q).pending = none ↔ Fits b m q := by
  constructor
  · intro ok
    have h := ordered b m q
    exact h.endRule ok ▸ h.affordable
  · intro fit
    induction q generalizing b m with
    | nil => rfl
    | cons e q ih =>
      obtain ⟨a,z,rest⟩ := fits_cons.mp fit
      rw [settle,if_pos ⟨a,z⟩]
      exact ih _ _ rest

-- Any affordable prefix can be committed independently. The first
-- refused action cannot be replaced by a later failure or a success.
theorem resume {b m q} (ok : Fits b m q) (r : Trace) :
    settle b m (q ++ r) =
    let t := settle (b-fuel q) (m-size q) r
    ⟨q ++ t.committed,t.pending⟩ := by
  induction q generalizing b m with
  | nil => simp [size,fuel]
  | cons e q ih =>
    obtain ⟨a,z,rest⟩ := fits_cons.mp ok
    rw [List.cons_append,settle,if_pos ⟨a,z⟩,ih rest]
    simp [fuel,size,Nat.sub_sub]

theorem prefix_of_run (b m q) : ∃ tail, q = (settle b m q).committed ++ tail := by
  have ok := ordered b m q
  cases h : (settle b m q).pending with
  | none => exact ⟨[],by rw [List.append_nil,ok.endRule h]⟩
  | some x =>
    obtain ⟨r,hr⟩ := (ok.first x h).1
    exact ⟨x::r,hr⟩

end Fallible
