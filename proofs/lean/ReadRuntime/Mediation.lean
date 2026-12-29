import ReadRuntime.Projection

namespace ReadRuntime
open CsvRead

variable {h : Host} {r : Request} {s : String} {o : Object}

def reached (h : Host) (r : Request) (s : String) (o : Object) :=
  r.input.length ≤ pathLimit ∧ r.text = some s ∧ h.lookup s = some o

theorem at_grant (hit : reached h r s o) :
    path h r = admitted h r s o := by
  simp [path,textOf,Nat.not_lt.mpr hit.1,hit.2.1,summary,hit.2.2]

theorem authorized (ok : Allowed r (h.world r) s o) :
    path h r = transferRun h r s o (h.fetch o.path) := by
  rw [at_grant (s:=s) (o:=o) ⟨ok.bounded,ok.decoded,ok.resolved⟩,
    admitted,if_pos ((allows_iff ..).mpr ok.root)]

theorem pending (ok : Allowed r (h.world r) s o) :
    let t := h.fetch o.path
    sent r s o <+: obtained r s o t ∧
    obtained r s o t <+: (path h r).exit.journal ∧
    visible (sent r s o) = asking r s o ∧ visible (obtained r s o t) = answer r s o t ∧
    (∀ n, Event.reply n ∉ visible (sent r s o)) ∧
    (∀ z, Event.received z ∉ visible (sent r s o)) := by
  rw [authorized ok]
  refine ⟨List.prefix_append ..,?_,rfl,rfl,?_,?_⟩
  · cases t : h.fetch o.path with
    | unopened | interrupted => exact List.prefix_append ..
    | complete a xs =>
      simp only [transferRun]
      split
      · exact (List.prefix_append ..).trans
          ((List.prefix_append ..).trans (List.prefix_append ..))
      · exact (List.prefix_append ..).trans ((List.prefix_append ..).trans
          ((List.prefix_append ..).trans (List.prefix_append ..)))
  · simp [sent,checked,resolved,beginRead,visible,Action.project]
  · simp [sent,checked,resolved,beginRead,visible,Action.project]

/-- For a bounded path, identity stability is necessary even when the
    only observation is an interrupted read before any reply. -/
theorem stability_iff (cat : r.category = true) (size : r.input.length ≤ pathLimit) :
    (∀ j, j <+: (path h r).exit.journal → Safe r (h.world r) (visible j)) ↔
      Stable (h.world r) r := by
  constructor
  · intro all s o a text found grant opened
    have ok : Allowed r (h.world r) s o :=
      ⟨size,text,found,(allows_iff ..).mp grant⟩
    have cut := all _ (pending ok).2.1
    rw [(pending ok).2.2.2.1] at cut
    exact Classical.byContradiction fun ne => switched ok opened ne cut
  · exact fun stable _ sub => safe cat stable sub

def harmless : Action → Bool
  | .model e => mediationOnly e
  | .exports | .arguments | .grantSnapshot | .releasePath => true
  | .diagnostic name value n => decide (name = "fs_read" ∧ value = -403 ∧ n = 0)
  | _ => false

theorem stop_before_read (blocked : ∀ s o, ¬ Allowed r (h.world r) s o) :
    ∀ j, j <+: (path h r).exit.journal → ∀ e ∈ j, harmless e = true := by
  intro j cut e member
  have seen := cut.subset member
  clear cut member
  simp only [path,textOf] at seen
  split at seen
  · simp [summary,beginRead,emit] at seen
    rcases seen with rfl | rfl | rfl | rfl <;> rfl
  next size =>
    cases txt : r.text with
    | none =>
      simp [txt,summary,beginRead,emit] at seen
      rcases seen with rfl | rfl | rfl | rfl <;> rfl
    | some s =>
      cases found : h.lookup s with
      | none =>
        simp [txt,summary,found,resolved,beginRead,emit] at seen
        rcases seen with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      | some o =>
        have no : ¬r.allows o.path = true :=
          fun grant => blocked s o ⟨Nat.le_of_not_lt size,txt,found,(allows_iff ..).mp grant⟩
        simp [txt,summary,found,admitted,no,checked,resolved,beginRead,emit] at seen
        rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end ReadRuntime
