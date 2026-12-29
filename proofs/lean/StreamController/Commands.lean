import StreamController.Guarantee
namespace StreamController
open StreamLine StreamBudget

/-- One less than the allowed transfer. This freedom is deliberate.
    Saturation can make different limits observationally indistinguishable. -/
abbrev Quota := Nat → Bytes → Nat

def encode (q : Quota) : Event → Pulse
  | .ask k _ => .issue k
  | .delay k => .delay k
  | .commit k _ xs => .transfer k (q k xs+1)
  | .reply k ok => .reply k ok
  | .cancel => .cancel

def Fits (q : Quota) (p : Policy) (m : Memory) : Event → Prop
  | .commit k op xs => ∀ t, op = request p t → legal p t xs = true →
      bytes p m (q k xs+1) t = xs
  | _ => True

def Realizes (q : Quota) (p : Policy) (m : Memory) : List Event → Prop
  | [] => True
  | x::es => Fits q p m x ∧ Realizes q p (change m x) es

def minimal : Quota := fun _ xs => xs.length - 1

variable {p : Policy} {m : Memory} {es : List Event} {q : Quota}
  {s u : State} {x : Event}

theorem minimal_fits (h : Physical m x) : Fits minimal p m x := by
  cases x with
  | commit k op xs =>
    intro t eq allowed
    subst op
    cases t with
    | read =>
      have len : xs.length ≤ p.capacity := transfer allowed
      by_cases zero : xs = []
      · simp [bytes,h.2 zero,zero]
      · simp only [bytes,minimal,Nat.sub_add_cancel (List.length_pos_iff.mpr zero),
          Nat.min_eq_right len]
        exact (List.prefix_iff_eq_take.mp h.1).symm
    | write buf lf =>
      have ok : xs ≠ [] ∧ xs <+: buf := transfer allowed
      simp only [bytes,minimal,Nat.sub_add_cancel (List.length_pos_iff.mpr ok.1)]
      exact (List.prefix_iff_eq_take.mp ok.2).symm
    | _ => exact Eq.symm (transfer allowed)
  | _ => trivial

theorem canonical (h : Faithful m es) (p) : Realizes minimal p m es := by
  induction es generalizing m with
  | nil => trivial
  | cons _ _ ih => exact ⟨minimal_fits h.1,ih h.2⟩

theorem realizes_prefix (h : Realizes q p m es) {pre} (part : pre <+: es) :
    Realizes q p m pre := by
  obtain ⟨tail,rfl⟩ := part
  induction pre generalizing m with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1,ih h.2⟩

theorem selected (ok : step p s x = some u) (fits : Fits q p m x) :
    select p m s (encode q x) = some x := by
  cases x with
  | ask k op =>
    cases s with
    | ready n t =>
      simp [step] at ok
      simp [select,encode,ok.1.2]
    | _ => simp [step] at ok
  | commit k op xs =>
    cases s with
    | pending n t c =>
      simp [step] at ok
      have same := fits t ok.1.2.1 ok.1.2.2
      simp [select,encode,ok.1.2.1,same]
    | _ => simp [step] at ok
  | _ => rfl

end StreamController
