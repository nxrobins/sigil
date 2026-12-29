import KvShim.Execute

namespace KvShim
open KeyValue
open KvIdentity (Session stamp Ticket snapshot)

def segment (i : Session) (vs : List Visit) :=
  (tags vs).flatMap (effect (evidence i))

theorem before_reply {d y} (ok : summary d = some y) :
    ∃ n, y.journal = (sequence d.route).flatMap (effect d) ++ [.reply y.code n] := by
  unfold summary evaluate at ok
  split at ok
  · contradiction
  split at ok <;> cases ok
  · exact ⟨none,rfl⟩
  · exact ⟨some _,rfl⟩

theorem final_reply (i : Session) :
    ∃ n, i.result.journal = segment i (path i) ++ [.reply i.result.code n] := by
  rw [segment,path,(executes _).2]
  exact before_reply (meaning i).2.2

theorem joined (i a b) : segment i (a ++ b) = segment i a ++ segment i b := by
  simp [segment,tags]

theorem strict_cut {i vs} (part : vs <+: path i) :
    segment i vs <+: i.result.journal ∧ segment i vs ≠ i.result.journal := by
  obtain ⟨n,h⟩ := final_reply i
  rw [h]
  obtain ⟨ys,eq⟩ := part
  rw [←eq,joined,List.append_assoc]
  exact ⟨List.prefix_append ..,fun same => by
    have hlen := congrArg List.length same
    simp at hlen⟩

def current (i : Session) (vs : List Visit) : Journal :=
  if vs = path i then i.result.journal else segment i vs

theorem current_prefix {i vs} (part : vs <+: path i) :
    current i vs <+: i.result.journal ∧
      (current i vs = i.result.journal ↔ vs = path i) := by
  unfold current
  split
  next done => exact ⟨List.prefix_refl _,iff_of_true rfl done⟩
  next more => exact ⟨(strict_cut part).1,iff_of_false (strict_cut part).2 more⟩

/-- If a library call is still outstanding we can stop even within the
    observations assigned to a single block. No reply has been seen yet. -/
theorem inside {i pre v more} (atBlock : path i = pre ++ v :: more) {localLog}
    (inner : localLog <+: segment i [v]) :
    segment i pre ++ localLog <+: i.result.journal ∧
    segment i pre ++ localLog ≠ i.result.journal := by
  have p : pre ++ [v] <+: path i := ⟨more,by simp [atBlock]⟩
  have outer := strict_cut p
  rw [joined] at outer
  have sub : segment i pre ++ localLog <+: segment i pre ++ segment i [v] := by
    obtain ⟨t,eq⟩ := inner
    exact ⟨t,by rw [List.append_assoc,eq]⟩
  refine ⟨sub.trans outer.1,fun bad => ?_⟩
  rw [bad] at sub
  exact outer.2 (outer.1.eq_of_length (Nat.le_antisymm outer.1.length_le sub.length_le))

def signalsAt (h : WriteShim.Hooks) (i : Session) (vs : List Visit) :=
  (trace h (evidence i) (tags vs)).map (i.method,·)

theorem growing {i vs} (part : vs <+: path i) (h) :
    signalsAt h i vs <+: (expected i h).signals := by
  have well : signalsAt h i (path i) = (expected i h).signals := by
    simp only [signalsAt,trace,path,(executes _).2,reveals (meaning i).2.2]
    rfl
  rw [←well]
  obtain ⟨rest,eq⟩ := part
  rw [←eq]
  simp [signalsAt,trace,tags,List.filterMap_append]

end KvShim
