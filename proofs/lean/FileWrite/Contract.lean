import FileWrite.Guest

namespace FileWrite

/-- The guest must run, return exactly once and preserve guest state.
    No path grants can be derived from the evidence or the descriptor. -/
def Meets (raw : Image) : Prop :=
  ∀ i : Input, i.valid → ∀ reads roots w ts files,
    let r := i.request reads roots
    Stable r w →
    ∃ v j, invoke raw i reads roots w ts = some ⟨j,v,i.mem,i.bump⟩ ∧
      replies j = [v] ∧ v ∈ ([0,-400,-403,-404,-413,-500] : List Int) ∧
      (∀ a, a <+: j → observed files a = files ∨ OpenCut r w a files) ∧
      (∀ o, (¬ ∃ xs, Authorized r w o xs) → ∀ a, a <+: j → observed files a o = files o) ∧
      (v = 0 → ∃ o xs, Authorized r w o xs ∧ observed files j = replaceAt files o xs ∧
        exits xs.length j = [(0,xs.length)]) ∧
      (∀ o xs, (mediate r w).result = .transfer o xs → (serve o xs ts).status ≠ .ok →
        v = -500 ∧ exits xs.length j = [(-500,0)] ∧ writes (serve o xs ts).events <+: xs ∧
        writes (serve o xs ts).events ≠ xs ∧
        observed files j = replaceAt files o (writes (serve o xs ts).events)) ∧
      (∀ s o, decode r.guest = .ok (s,i.payload) → w.parentAndLeaf s = .found o →
        (¬ ∃ p ∈ roots, p <+: o.path) →
        v = -403 ∧ j = (checked s o false).map Entry.mediate ++ [.refused .denied true] ∧
        observed files j = files) ∧
      (∀ s o, i.payload.length ≤ bodyCap →
        String.fromUTF8? (ByteArray.mk i.path.toArray) = some s →
        w.parentAndLeaf s = .found o → (∃ p ∈ roots, p <+: o.path) →
        w.openUnix o.path = .createdOrTruncated o → Progressing ts →
        v = 0 ∧ observed files j = replaceAt files o i.payload)

theorem correct : Meets template := by
  intro i valid reads roots w ts files r stable
  obtain ⟨v,hv,code,hr⟩ := exact_return valid reads roots w ts
  refine ⟨v,_,hr,hv,code,fun _ part => every_cut stable part files,
    fun o no _ part => frame stable part files o no,?_,?_,?_,?_⟩
  · rintro rfl
    exact only_success stable hv files
  · intro o xs dec bad
    obtain ⟨h,t⟩ := no_rollback dec bad files
    exact ⟨(List.cons.inj (hv.symm.trans h)).1,t⟩
  · intro s o d l no
    have den := denial (r:=r) d l no ts files
    have h : replies (history r w ts) = [-403] := by rw [den.1]; rfl
    exact ⟨(List.cons.inj (hv.symm.trans h)).1,den⟩
  · intro s o limit name l root op hp
    obtain ⟨j,h,postEq⟩ := required_guest (reads:=reads) valid limit name l root op hp files
    rw [hr] at h
    cases h
    exact ⟨rfl,postEq⟩

def check (raw : Image) := decide (raw = template)

theorem sound {raw} (h : check raw = true) : Meets raw := by
  have eq := of_decide_eq_true h
  rw [eq]
  exact correct

end FileWrite
