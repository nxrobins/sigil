import ReadDisclosure.Privacy

namespace ReadDisclosure.Samples
open CsvRead CsvRead.Sample ReadProvider ReadProvider.Example ReadRuntime

def restricted : Request := {request with roots := [[[98]]]}

def queryCase (fs : Installation) (r : Request) (e : Evidence) : Input :=
  ⟨fs,{},r,Cases.basic.arena,7,e⟩

def refused := queryCase files restricted (.resolved "a/b" (absolute obj.path) none)
def missing := queryCase {files with table := fun _ => none} restricted (.missing "a/b")

def denialReply : Reply := ⟨some ("a/b",obj),.unopened⟩
def contents (xs : Bytes) :=
  queryCase {files with source := fun _ => xs} request
    (fixture "a/b" obj.path handle (xs.map fun b => .chunk 4 [b]))
def received (xs : Bytes) : Reply := ⟨some ("a/b",obj),.complete obj xs⟩

theorem refused_ok {p} (pass : accepts p = true) : Valid p refused denialReply :=
  ⟨pass,by decide,by decide,by decide,
    (ReadStartup.iff_ready ..).mp (by decide +kernel),by decide +kernel⟩

theorem missing_ok {p} (pass : accepts p = true) : Valid p missing absent :=
  ⟨pass,by decide,by decide,by decide,
    (ReadStartup.iff_ready ..).mp (by decide +kernel),by decide +kernel⟩

theorem blank_ok {p} (pass : accepts p = true) : Valid p (contents []) (received []) :=
  ⟨pass,by decide,by decide,by decide,
    (ReadStartup.iff_ready ..).mp (by decide +kernel),by decide +kernel⟩

theorem lf_ok {p} (pass : accepts p = true) : Valid p (contents [10]) (received [10]) :=
  ⟨pass,by decide,by decide,by decide,
    (ReadStartup.iff_ready ..).mp (by decide +kernel),by decide +kernel⟩

theorem resolution {p} (pass : accepts p = true) (m) :
    refused.request = missing.request ∧ refused.budget = missing.budget ∧
    check p refused m = some (view m (.failure .forbidden)) ∧
    check p missing m = some (view m (.failure .missing)) ∧
    check p refused m ≠ check p missing m := by
  have denied := refused_ok pass
  have no := missing_ok pass
  have a := (denial_iff denied).mpr ⟨"a/b",_,rfl⟩
  have b := unresolved no (s:="a/b") rfl
  rw [emitted denied,emitted no,a,b]
  exact ⟨rfl,rfl,rfl,rfl,fun diff => by cases (exact_view ..).mp (Option.some.inj diff)⟩

theorem length {p} (pass : accepts p = true) (m) :
    (contents []).request = (contents [10]).request ∧
    (contents []).budget = (contents [10]).budget ∧
    check p (contents []) m = some ⟨.ok [] 1,[]⟩ ∧
    check p (contents [10]) m = some ⟨.ok [] 2,[]⟩ := by
  rw [emitted (blank_ok pass),emitted (lf_ok pass)]
  have a : (contents []).signal (received []) = .returned [] 0 := by decide +kernel
  have b : (contents [10]).signal (received [10]) = .returned [] 1 := by decide +kernel
  rw [a,b]
  cases m <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem before_grant {p} (pass : accepts p = true) :
    (.canonicalize "a/b") ∈ visible (refused.exit denialReply).journal ∧
    (∀ a ∈ (refused.exit denialReply).journal, harmless a = true) := by
  exact ⟨by decide +kernel,
    (protected_cut (refused_ok pass) ⟨"a/b",_,rfl⟩ _ (List.prefix_refl _)).1⟩

end ReadDisclosure.Samples
