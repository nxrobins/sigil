import CsvRead.Provider

namespace CsvRead
open Event

/-- The point-of-use premises include the same canonical name used by the
    actual read. A category label alone cannot supply these premises. -/
structure Allowed (r : Request) (w : World) (s : String) (o : Object) : Prop where
  bounded : r.input.length ≤ pathLimit
  decoded : r.text = some s
  resolved : w.lookup s = some o
  root : ∃ p ∈ r.roots, p <+: o.path

def asking (r s o) := prelude r s o true ++ [read o.path]
def answer (r s o t) := asking r s o ++ [received t]

/-- Specification for the part after an authorized read starts. A failed
    write after bump allocation keeps the reservation in the history. -/
inductive After (r : Request) (w : World) (s : String) (o : Object) : History → Prop where
  | unopened : w.fetch o.path = .unopened →
      After r w s o (finish (answer r s o .unopened) (.error .io))
  | short {a xs} : w.fetch o.path = .interrupted a xs →
      After r w s o (finish (answer r s o (.interrupted a xs)) (.error .io))
  | large {a xs} : w.fetch o.path = .complete a xs → fileLimit < xs.length →
      After r w s o (finish (answer r s o (.complete a xs)) (.error .tooLarge))
  | reserve {a xs} : w.fetch o.path = .complete a xs → xs.length ≤ fileLimit →
      w.store = .unavailable →
      After r w s o (finish (answer r s o (.complete a xs)) (.error .reserve))
  | copy {a xs} : w.fetch o.path = .complete a xs → xs.length ≤ fileLimit →
      w.store = .afterBump →
      After r w s o (finish (answer r s o (.complete a xs) ++
        [bump r.bump (r.bump + xs.length)]) (.error .copy))
  | success {a xs} : w.fetch o.path = .complete a xs → xs.length ≤ fileLimit →
      w.store = .written →
      After r w s o (finish (answer r s o (.complete a xs) ++
        [bump r.bump (r.bump + xs.length), write r.bump xs]) (.data r.bump xs))

inductive Protocol (r : Request) (w : World) : History → Prop where
  | long : pathLimit < r.input.length →
      Protocol r w (finish [call r.input] (.error .longPath))
  | bad : r.input.length ≤ pathLimit → r.text = none →
      Protocol r w (finish [call r.input] (.error .malformed))
  | missing {s} : r.input.length ≤ pathLimit → r.text = some s → w.lookup s = none →
      Protocol r w (finish [call r.input, canonicalize s, resolved none] (.error .unresolved))
  | denied {s o} : r.input.length ≤ pathLimit → r.text = some s → w.lookup s = some o →
      (¬ ∃ p ∈ r.roots, p <+: o.path) →
      Protocol r w (finish (prelude r s o false) (.error .forbidden))
  | reading {s o h} : Allowed r w s o → After r w s o h → Protocol r w h

variable {r : Request} {w : World} {s : String} {o : Object} {h : History}

theorem space {xs : Bytes} (room : r.input.length ≤ pathLimit) (size : xs.length ≤ fileLimit) :
    r.bump + xs.length ≤ memoryLimit := by
  simp only [Request.bump,fileLimit,pathLimit,memoryLimit] at *
  omega

theorem classified (ok : Allowed r w s o) :
    After r w s o (fetch r w o.path (prelude r s o true)) := by
  unfold fetch
  cases h : w.fetch o.path with
  | unopened => exact .unopened h
  | interrupted a xs => exact .short h
  | complete a xs =>
    by_cases lim : fileLimit < xs.length
    · simp only [place, if_pos lim]; exact .large h lim
    have fit := Nat.le_of_not_lt lim
    have avail := space ok.bounded fit
    cases k : w.store
    · simp only [place, if_neg lim, or_true, if_true]; exact .reserve h fit k
    · simp only [place, if_neg lim, Nat.not_lt.mpr avail, reduceCtorEq, or_self, if_false, if_true]
      exact .copy h fit k
    · simp only [place, if_neg lim, Nat.not_lt.mpr avail, reduceCtorEq, or_self, if_false]
      exact .success h fit k

theorem protocol (r w) : Protocol r w (provider r w) := by
  unfold provider
  split
  · exact .long (by assumption)
  next fit =>
    have lim := Nat.le_of_not_lt fit
    cases txt : r.text with
    | none => exact .bad lim txt
    | some s =>
      simp only [authorize]
      cases found : w.lookup s with
      | none => exact .missing lim txt found
      | some obj =>
        simp only
        split
        next granted =>
          have ok : Allowed r w s obj := ⟨lim,txt,found,(allows_iff ..).mp granted⟩
          exact .reading ok (classified ok)
        next absent => exact .denied lim txt found (fun p => absent ((allows_iff ..).mpr p))

theorem After.exact (ok : Allowed r w s o) (z : After r w s o h) :
    fetch r w o.path (prelude r s o true) = h := by
  cases z with
  | unopened h | short h => rw [fetch,h]; rfl
  | large h big => simp only [fetch, h, place, if_pos big]; rfl
  | reserve h lim f | copy h lim f | success h lim f =>
    have avail := space ok.bounded lim
    simp only [fetch,h,place,f,Nat.not_lt.mpr lim,Nat.not_lt.mpr avail,reduceCtorEq,or_self,
      or_true,if_false,if_true] <;> rfl

theorem exact_history : mediate r w = some h ↔ r.category = true ∧ Protocol r w h := by
  unfold mediate
  split
  next accepted =>
    simp only [Option.some.injEq,accepted,true_and]
    constructor
    · rintro rfl; exact protocol r w
    intro z
    cases z with
    | long lim => rw [provider,if_pos lim]
    | bad lim txt => rw [provider,if_neg (Nat.not_lt.mpr lim),txt]
    | missing lim txt found =>
      simp only [provider, Nat.not_lt.mpr lim, if_false, txt, authorize, found]
    | denied lim txt found no =>
      have deny := mt (allows_iff ..).mp no
      simp only [provider,Nat.not_lt.mpr lim,if_false,txt,authorize,found,deny, Bool.false_eq_true]
    | reading ok stage =>
      simp only [provider,Nat.not_lt.mpr ok.bounded,if_false,ok.decoded,authorize,
        ok.resolved,(allows_iff ..).mpr ok.root,if_true]
      exact stage.exact ok
  next refused => simp [refused]

end CsvRead
