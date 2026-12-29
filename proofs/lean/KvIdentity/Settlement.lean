import KvIdentity.Transfer

namespace KvIdentity
open KeyValue

variable {d : Disk} {s : Slot} {v : Service} {xs : Octets}

theorem on_success (ok : (put s v xs).code = 0) (d : Disk) :
    let out := applyActs d s (put s v xs).events
    out.files (site s .value) =
        some ⟨((d.files (site s .temp)).map File.id).getD d.next,xs⟩ ∧
    out.files (site s .temp) = none ∧
    out.next = if (d.files (site s .temp)).isSome then d.next else d.next+1 := by
  obtain ⟨h,finish,r⟩ := put_ok.mp ok
  simp only [put,h,if_true,ending,finish,ne_eq,not_true_eq_false,if_false,r]
  rw [acts_append,transferred,delivered_all finish]
  change (publishAt (staged d s xs) s).files _ = _ ∧
    (publishAt (staged d s xs) s).files _ = _ ∧ (publishAt (staged d s xs) s).next = _
  simp only [publishAt,assign,site_eq,if_true,true_and,
    reduceCtorEq,if_false,(staged_at ..).1,(staged_at ..).2.2]

theorem uncommitted (h : v.openOK = true) (bad : (stage s v xs).status ≠ .ok)
    (d : Disk) :
    let bs := FileWrite.writes (stage s v xs).events
    (put s v xs).code = -500 ∧ bs <+: xs ∧ bs ≠ xs ∧
    applyActs d s (put s v xs).events = staged d s bs := by
  obtain ⟨code,part,ne,_⟩ := failed_transfer h bad (view d s)
  refine ⟨code,part,ne,?_⟩
  simp only [put,h,if_true,ending,if_pos bad,List.append_nil,transferred]

theorem rename_failure (h : v.openOK = true) (done : (stage s v xs).status = .ok)
    (bad : v.renameOK = false) (d : Disk) :
    let f := staged d s xs
    (put s v xs).code = -500 ∧ applyActs d s (put s v xs).events =
      if v.cleanupOK then assign f (site s .temp) none else f := by
  refine ⟨(failed_rename h done bad (view d s)).1,?_⟩
  cases clean : v.cleanupOK <;>
    simp only [put,h,if_true,ending,done,ne_eq,not_true_eq_false,if_false,bad,
      Bool.false_eq_true,clean] <;>
    rw [acts_append,transferred,delivered_all done] <;> rfl

theorem unchanged_until {as : List Act} (keep : Act.publish ∉ as) (no : Act.deleted ∉ as) :
    (applyActs d s as).files (site s .value) = d.files (site s .value) := by
  have ne : site s .value ≠ site s .temp := by simp [site_eq]
  induction as generalizing d with
  | nil => rfl
  | cons a more ih =>
    simp only [List.mem_cons,not_or] at keep no
    change (applyActs (changeAt d s a) s more).files _ = _
    rw [ih keep.2 no.2]
    cases a with
    | handle e => cases e <;> simp [changeAt,writing_away ne]
    | _ => simp_all [changeAt,writing_away ne,assign]

theorem get_frame {i c as} (part : as <+: (read i v c).events) :
    applyActs d s as = d := by
  have each : ∀ a ∈ (read i v c).events, ∀ f, changeAt f s a = f := by
    unfold KeyValue.read
    split
    · simp [changeAt]
    · split
      · simp [changeAt]
      · simp only [receive]
        split <;> simp [changeAt]
  have sub : ∀ a ∈ as, ∀ f, changeAt f s a = f := fun a h => each a (part.subset h)
  clear each part
  induction as with
  | nil => rfl
  | cons a more ih =>
    change applyActs (changeAt d s a) s more = d
    rw [sub a (by simp)]
    exact ih fun x h => sub x (by simp [h])

theorem erased {c} (ok : (delete v c).code = 0) (d : Disk) (s) :
    applyActs d s (delete v c).events = assign d (site s .value) none := by
  unfold delete at ok ⊢
  split at ok <;> simp_all
  split at ok <;> simp_all
  rfl

end KvIdentity
