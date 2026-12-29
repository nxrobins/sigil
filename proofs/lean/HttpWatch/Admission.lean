import HttpWatch.Channel

namespace HttpWatch
open HttpHost

def decision (i n : Nat) (spawn : Bool) : Op :=
  if n ≥ 64 then .compensate i else if spawn then .spawn i else .failed i

/-- A successful spawn is linearized when the worker becomes runnable.
    Its parent need not have returned from the spawn call yet. -/
structure Admission where
  earlier : List Op
  ticket : Nat
  previous : Nat
  between : List Op
  /-- Availability if requested. A full call never tries to spawn. -/
  spawned : Bool
  deriving Repr, DecidableEq

def Admission.schedule (a : Admission) (t : Nat) : Schedule :=
  ⟨a.previous,a.spawned,t⟩

def Admission.trace (a : Admission) :=
  a.earlier ++ (.add a.ticket a.previous :: a.between ++
    [decision a.ticket a.previous a.spawned])

def Admission.admit (a : Admission) : Option Pool :=
  if a.between.all (fun op => op.id != a.ticket) then replayPool {} a.trace else none

theorem distinct {ops p q i} (clean : ∀ a ∈ ops, Op.id a ≠ i)
    (ok : replayPool p ops = some q) : q.slots[i]? = p.slots[i]? := by
  induction ops generalizing p with
  | nil => cases ok;rfl
  | cons op ops ih =>
    obtain ⟨u,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    simp only [List.forall_mem_cons] at clean
    exact (ih clean.2 rest).trans (no_change h clean.1)

theorem history {a : Admission} {q} (ok : a.admit = some q) :
    q.Safe ∧ ∃ p u v, replayPool {} a.earlier = some p ∧
      p.slots.length = a.ticket ∧ p.count = a.previous ∧ p.Safe ∧
      p.step (.add a.ticket a.previous) = some u ∧ u.count = p.count+1 ∧
      replayPool u a.between = some v ∧ v.slots[a.ticket]? = u.slots[a.ticket]? ∧ v.Safe ∧
      v.step (decision a.ticket a.previous a.spawned) = some q := by
  unfold Admission.admit at ok
  split at ok
  case isFalse => contradiction
  rename_i clean
  have done := ok
  refine ⟨reachable done,?_⟩
  unfold Admission.trace at done
  obtain ⟨p,hp,h⟩ := initial_segment done
  obtain ⟨u,add,more⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,d,last⟩ := initial_segment more
  simp [replayPool] at last
  have initial := reachable hp
  have safe := balance initial add
  refine ⟨p,u,v,hp,?_,?_,initial,add,?_,d,distinct ?_ d,all_steps safe d,last⟩
  · simp [Pool.step] at add;exact add.1.1.symm
  · exact (lifecycle add rfl).2.1
  · have e := (lifecycle add rfl).2
    exact e.2.1.trans (congrArg Nat.succ e.1.symm)
  · simpa using clean

theorem rotated {a : Admission} {q} (ok : a.admit = some q) (t) :
    q.slots[a.ticket]? = some (if reserve (a.schedule t) = .held then .live else .spent) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := history ok
  simp only [decision] at last
  split at last
  · rename_i h
    simpa [Op.id,reserve,Admission.schedule,h] using (lifecycle last rfl).2.1
  · rename_i h
    split at last <;> rename_i e <;>
      simpa [Op.id,reserve,Admission.schedule,h,e] using (lifecycle last rfl).2.1

theorem active {a : Admission} {q} (ok : a.admit = some q) {t}
    (live : reserve (a.schedule t) = .held) (j) : State.Valid ⟨q,[],.starting⟩ j a.ticket := by
  have h := rotated ok t
  rw [if_pos live] at h
  exact ⟨(history ok).1,h,List.nil_prefix,List.nil_prefix⟩

theorem refused {a : Admission} {q} (ok : a.admit = some q) {t}
    (no : reserve (a.schedule t) ≠ .held) {ops r} (next : replayPool q ops = some r) :
    r.slots[a.ticket]? = some .spent ∧ ∀ op ∈ ops, Op.id op ≠ a.ticket := by
  have h := rotated ok t
  rw [if_neg no] at h
  exact retired h next

end HttpWatch
