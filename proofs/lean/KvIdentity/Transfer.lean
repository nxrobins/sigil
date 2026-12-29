import KvIdentity.Lifetime

namespace KvIdentity
open KeyValue

def applyActs (d : Disk) (s : Slot) (as : List Act) :=
  as.foldl (fun f a => changeAt f s a) d

theorem acts_append (d s a b) :
    applyActs d s (a ++ b) = applyActs (applyActs d s a) s b := List.foldl_append

theorem from_effects (d : Disk) {j : Journal} {s : Slot} {as : List Act}
    (same : effects j = as.map (fun a => (s,a))) : applyLog d j = applyActs d s as := by
  have fold (j : Journal) (d : Disk) :
      applyLog d j = (effects j).foldl (fun f e => changeAt f e.1 e.2) d := by
    induction j generalizing d with
    | nil => rfl
    | cons x xs ih =>
      rw [show applyLog d (x::xs) = applyLog (step d x) xs from rfl,ih]
      cases x <;> rfl
  rw [fold,same,List.foldl_map]
  rfl

def staged (d : Disk) (s : Slot) (bs : Octets) :=
  writing d (site s .temp) (fun _ => bs)

theorem staged_at (d s bs) :
    (staged d s bs).files (site s .temp) =
      some ⟨((d.files (site s .temp)).map File.id).getD d.next,bs⟩ ∧
    (staged d s bs).files (site s .value) = d.files (site s .value) ∧
    (staged d s bs).next = if (d.files (site s .temp)).isSome then d.next else d.next+1 := by
  refine ⟨writing_at d _ (fun _ => bs),writing_away (by simp [site_eq]) d _,?_⟩
  unfold staged writing
  split <;> rename_i h <;> simp [h,assign]

theorem accumulate (d s x y) :
    writing (staged d s x) (site s .temp) (· ++ y) = staged d s (x ++ y) := by
  unfold staged
  rw [writing,writing_at]
  unfold writing
  cases d.files (site s .temp) <;> simp [assign] <;>
    funext b <;> by_cases e : b = site s .temp <;> simp [e]

theorem commits (d s bs es) :
    applyActs (staged d s bs) s (List.map Act.handle es) =
      staged d s (bs ++ FileWrite.writes es) := by
  induction es generalizing bs with
  | nil => simp [applyActs,FileWrite.writes]
  | cons e es ih =>
    change applyActs (changeAt (staged d s bs) s (.handle e)) s (es.map Act.handle) = _
    cases e <;> simp [changeAt,accumulate,ih,FileWrite.writes]

theorem transferred (d s es) :
    applyActs d s ([.openTemp,.truncate] ++ es.map Act.handle) =
      staged d s (FileWrite.writes es) := by
  rw [acts_append]
  exact commits d s [] es

theorem transfer_cut {s v xs es}
    (part : es <+: (stage s v xs).events) (d : Disk) :
    let saved := applyActs d s ([.openTemp,.truncate] ++ es.map Act.handle)
    let written := FileWrite.writes es
    (∃ st, FileWrite.run (handle s) (FileWrite.next xs) es = some st ∧
        FileWrite.Account xs written st) ∧ written <+: xs ∧
    saved.files (site s .value) = d.files (site s .value) ∧
    saved.files (site s .temp) =
      some ⟨((d.files (site s .temp)).map File.id).getD d.next,written⟩ := by
  obtain ⟨st,run,account,sub,_⟩ := staged_prefix part (view d s)
  rw [transferred]
  exact ⟨⟨st,run,account⟩,sub,(staged_at ..).2.1,(staged_at ..).1⟩

end KvIdentity
