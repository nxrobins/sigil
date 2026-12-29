import FileWrite.Journal

namespace FileWrite

variable {r : Request} {w : World} {ts : List Turn} {a : Journal}

/-- A cut can observe just the mediation, a refusal, or an open object.
    A pending operation can still settle beyond the observer's cut. -/
def OpenCut (r : Request) (w : World) (a : Journal) (files : Files) : Prop :=
  ∃ name o xs es st, Authorized r w o xs ∧ decode r.guest = .ok (name,xs) ∧
    w.openUnix o.path = .createdOrTruncated o ∧
    a = (checked name o true ++ [Mediation.openUnix o.path]).map Entry.mediate ++
      .truncate o :: es.map Entry.io ∧
    run o (next xs) es = some st ∧ Account xs (writes es) st ∧ writes es <+: xs ∧
    observed files a = replaceAt files o (writes es)

theorem before_open {ms : List Mediation} (h : a <+: ms.map Entry.mediate) (files) :
    observed files a = files := by
  obtain ⟨d,rfl,_⟩ := map_cut h
  exact unchanged ..

theorem every_cut (stable : Stable r w) (h : a <+: history r w ts) (files) :
    observed files a = files ∨ OpenCut r w a files := by
  unfold history at h
  rcases prefix_split h with pre | ⟨b,rfl,hb⟩
  · exact Or.inl (before_open pre files)
  cases dec : (mediate r w).result with
  | early f | reject f =>
    left
    rw [observed_append,unchanged]
    rw [dec,tail,List.prefix_cons_iff] at hb
    rcases hb with rfl | ⟨t,rfl,ht⟩
    · rfl
    · simp at ht
      subst t
      rfl
  | transfer o xs =>
    rw [dec,tail,List.prefix_cons_iff] at hb
    rcases hb with rfl | ⟨t,rfl,ht⟩
    · left; rw [List.append_nil,unchanged]
    obtain ⟨es,rfl,part⟩ := map_cut ht
    obtain ⟨au,op,name,d,before⟩ := transferred stable dec
    obtain ⟨u,hu,acc,hp,hh⟩ := cut (conforms o xs ts) part
    right
    exact ⟨name,o,xs,es,u,au,d,op,by rw [before],hu,acc,hp.trans hh,post hu ..⟩

theorem frame (stable : Stable r w) (h : a <+: history r w ts) (files o)
    (denial : ¬ ∃ xs, Authorized r w o xs) : observed files a o = files o := by
  rcases every_cut stable h files with eq | ⟨_,target,xs,_,_,au,_,_,_,_,_,_,postEq⟩
  · rw [eq]
  · have ne : o ≠ target := by
      rintro rfl
      exact denial ⟨xs,au⟩
    rw [postEq,replaceAt,if_neg ne]

theorem no_write_grant (n : r.writeRoots = []) (h : a <+: history r w ts) (files) :
    observed files a = files := by
  have no : ∀ o xs, ¬ Authorized r w o xs := by
    rintro o xs ⟨_,_,_,root,mem,_⟩
    simp [n] at mem
  exact funext fun o => frame (fun t xs _ au => (no t xs au).elim) h files o
    (fun ⟨xs,au⟩ => no o xs au)

theorem denial {s xs o} (d : decode r.guest = .ok (s,xs)) (l : w.parentAndLeaf s = .found o)
    (n : ¬ ∃ root ∈ r.writeRoots, root <+: o.path) (ts files) :
    history r w ts = (checked s o false).map Entry.mediate ++ [.refused .denied true] ∧
    observed files (history r w ts) = files := by
  rw [history,denied d l n]
  exact ⟨rfl,by rw [observed_append,unchanged]; rfl⟩

theorem interrupted_after_open {o xs} (g : (mediate r w).result = .transfer o xs) (ts files) :
    ∃ a, a <+: history r w ts ∧ observed files a = replaceAt files o [] := by
  refine ⟨(mediate r w).mediation.map Entry.mediate ++ [.truncate o], ?_, ?_⟩
  · unfold history
    simp only [g,tail]
    exact ⟨_,by rw [List.append_assoc]; rfl⟩
  · rw [observed_append,unchanged]; rfl

end FileWrite
