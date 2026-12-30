import ReadRuntime.Execution

namespace ReadRuntime
open CsvRead

variable {h : Host} {r : Request} {s : String} {o : Object} {a : Object} {xs : Bytes}

theorem status (txt : r.text = some s) (found : h.lookup s = some o)
    (ok : r.allows o.path = true) (tx : h.fetch o.path = .complete a xs) :
    (h.world r).store = (allocate h.arena r.bump xs.length).status := by
  simp [Host.world,txt,found,ok,tx]

theorem read_refines (txt : r.text = some s) (small : r.input.length ≤ pathLimit)
    (found : h.lookup s = some o) (ok : r.allows o.path = true) :
    (transferRun h r s o (h.fetch o.path)).exit.history =
      fetch r (h.world r) o.path (prelude r s o true) := by
  have same : (h.world r).fetch = h.fetch := rfl
  simp only [fetch,same]
  cases tx : h.fetch o.path with
  | unopened | interrupted => rfl
  | complete a xs =>
    simp only [transferRun]
    by_cases large : fileLimit < xs.length
    · rw [if_pos large,place,if_pos large]
      rfl
    · rw [if_neg large,status txt found ok tx]
      have room := CsvRead.space small (Nat.le_of_not_lt large)
      exact (output_agrees (a:=h.arena) (r:=r) xs room
        (obtained r s o (.complete a xs) ++ [.measure xs.length])).resolve_right large

/-- All normal results have the same observable event order as the
    independent provider. This equality is independent of object stability.
    The safety claim below needs it. -/
theorem correspondence (h r) :
    (path h r).exit.history = provider r (h.world r) := by
  have same : (h.world r).lookup = h.lookup := rfl
  simp only [path,textOf,provider,authorize,same]
  by_cases big : r.input.length > pathLimit
  · rw [if_pos big,if_pos big]
    rfl
  rw [if_neg big,if_neg big]
  cases txt : r.text with
  | none => rfl
  | some s =>
    simp only [summary]
    cases found : h.lookup s with
    | none => rfl
    | some o =>
      simp only [admitted]
      cases grant : r.allows o.path
      · rfl
      · exact read_refines txt (Nat.le_of_not_lt big) found grant

theorem packed_reply (h r) :
    (path h r).exit.raw = (path h r).exit.result.raw := by
  suffices ∀ y : History, y = provider r (h.world r) →
      (match y.result with
        | .error e => -(Int.ofNat e.code)
        | .data p bs => pack p bs.length) = y.result.raw from
    this _ (correspondence h r)
  rintro _ rfl
  have q := protocol r (h.world r)
  generalize provider r (h.world r) = t at *
  cases q with
  | reading ok stage =>
    cases stage with
    | success _ lim _ =>
      have room := CsvRead.space ok.bounded lim
      exact (abi (p:=r.bump) (by omega) lim).1
    | _ => rfl
  | _ => rfl

theorem mediation (cat : r.category = true) (h) :
    mediate r (h.world r) = some (path h r).exit.history := by
  rw [correspondence,mediate,if_pos cat]

theorem safe (cat : r.category = true) (stable : Stable (h.world r) r)
    {j} (cut : j <+: (path h r).exit.journal) :
    Safe r (h.world r) (visible j) :=
  every_prefix (mediation cat h) stable (cut.filterMap _)

theorem denied (cat : r.category = true)
    (no : ∀ s o, ¬Allowed r (h.world r) s o)
    {j} (cut : j <+: (path h r).exit.journal) :
    ∀ e ∈ visible j, mediationOnly e = true :=
  restricted (mediation cat h) no (cut.filterMap _)

end ReadRuntime
