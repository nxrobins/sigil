import KvIdentity.Uses

namespace KvIdentity
open KeyValue

variable {x : Context} {c : Call} {v : Service} {d : Disk} {j : Journal}
    {s : Slot} {a : Act} {b : Address}

def Separated (dir : Directory) (d : Disk) : Prop :=
  ∀ before, before <+: dir.changes →
    ∀ addr k, dir.system.atCut before addr = some k → d.files addr = none

theorem offsite (outside : ∀ r ∈ roles a, b ≠ site s r) (f) :
    (changeAt f s a).files b = f.files b := by
  cases a with
  | handle event =>
    have ne := outside .temp (by simp [roles])
    cases event <;> simp [changeAt,writing_away ne]
  | _ =>
    simp [roles] at outside
    simp_all [changeAt,publishAt,assign,writing_away]

theorem frame (quiet : ∀ (s : Slot) a, Entry.action s a ∈ j →
    ∀ r ∈ roles a, b ≠ site s r) (d) : (applyLog d j).files b = d.files b := by
  induction j generalizing d with
  | nil => rfl
  | cons e es ih =>
    change (applyLog (step d e) es).files b = _
    rw [ih (fun t a mem => quiet t a (by simp [mem]))]
    cases e with
    | action t a => exact offsite (quiet t a (by simp)) d
    | _ => rfl

theorem isolation (ok : ready x c = true)
    (sub : j <+: (run x.policy c v (view d)).journal) (separate : Separated x.dirs d) :
    Separated x.dirs (applyLog d j) := by
  intro before part addr k dir
  refine (frame (j:=j) (b:=addr) ?_ d).trans (separate before part addr k dir)
  intro s a mem r use eq
  obtain ⟨_,_,_,_,_,held,served,_⟩ := authorized ok sub mem
  rw [eq,(fixed held part).2.2 r (serves served use)] at dir
  contradiction

theorem confined (ok : ready x c = true)
    (sub : j <+: (run x.policy c v (view d)).journal)
    (change : (applyLog d j).files b ≠ d.files b) :
    ∃ i g r, decode c = .ok i ∧ choose x i = some g ∧ needed i.op r = true ∧
      b = (g.id,leaf (stem (x.digest i.key)) r) ∧
      ∀ before, before <+: x.dirs.changes →
        ∃ trail, ReadProvider.follow (x.dirs.system.atCut before) x.dirs.root g.path =
          some trail ∧ trail.key = g.id ∧ x.dirs.system.atCut before b = none := by
  apply Classical.byContradiction
  intro impossible
  apply change
  apply frame
  intro t e hit r use same
  obtain ⟨i,g,perm,chosen,addr,held,seen,_⟩ := authorized ok sub hit
  have need := serves seen use
  apply impossible
  refine ⟨i,g,r,perm.1,chosen,need,by rw [same,addr]; rfl,?_⟩
  intro before part
  obtain ⟨⟨trail,path,key⟩,_,vacant⟩ := fixed held part
  exact ⟨trail,path,key,by rw [same]; exact vacant r need⟩

theorem no_failure_publish {i s v c op}
    (fail : (perform i s v c op).code < 0) :
    Act.publish ∉ (perform i s v c op).events ∧
    Act.deleted ∉ (perform i s v c op).events := by
  cases op with
  | get =>
    constructor <;> intro mem <;> have eq := service mem <;> contradiction
  | put xs =>
    constructor
    · exact not_published (Int.ne_of_lt fail)
    · intro mem; have eq := service mem; contradiction
  | delete =>
    simp only [perform,delete] at fail ⊢
    (repeat' split at fail) <;> simp_all

theorem failed (sub : j <+: (run x.policy c v (view d)).journal)
    (bad : (run x.policy c v (view d)).code < 0) (slot : Slot) :
    (applyLog d j).files (site slot .value) = d.files (site slot .value) := by
  rcases every_cut sub with ⟨empty,_⟩ | ⟨i,t,as,perm,part,eff,_⟩
  · rw [from_effects (s:=slot) (as:=[]) d empty]; rfl
  · rw [from_effects d eff]
    by_cases eq : slot = t
    · rw [eq]
      rw [(selected_effect perm v _).1] at bad
      obtain ⟨left,right⟩ := no_failure_publish bad
      exact unchanged_until (fun mem => left (part.subset mem)) (fun mem => right (part.subset mem))
    · rw [← from_effects d eff]
      apply frame
      intro u a hit r _ equal
      have found : (u,a) ∈ effects j := List.mem_filterMap.mpr ⟨_,hit,rfl⟩
      rw [eff] at found
      obtain ⟨_,_,h⟩ := List.mem_map.mp found
      exact eq ((site_eq.mp equal).1.trans (congrArg Prod.fst h).symm)

end KvIdentity
