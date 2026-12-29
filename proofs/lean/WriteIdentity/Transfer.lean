import WriteIdentity.Decision
import HostOperations.Witness

namespace WriteIdentity
open FileWrite

def Job.sink (j : Job) (f : System) (z : Route) : HostEffects.Sink :=
  ⟨j.before,j.path,j.reads,j.writes,z.world j,project f.names f.files⟩

variable {f : System} {j : Job} {d : Destination} {h : Handle}
  {s wire k} {xs : Bytes} {a : Attempt}

theorem layout (valid : j.valid = true) :
    j.before.length = 1024 ∧ j.path.length = 8 ∧ j.reads.length ≤ 256 ∧
    j.writes.length ≤ 256 ∧ (∀ p ∈ j.reads, ReadProvider.normal p = true) ∧
    (∀ p ∈ j.writes, ReadProvider.normal p = true) := by
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  exact ⟨valid.1.1.1,valid.1.1.2.1,valid.1.1.2.2.1,valid.1.1.2.2.2,valid.1.2,valid.2⟩

theorem input (valid : j.valid = true) (cap : xs.length ≤ bodyCap) :
    (j.input xs).valid :=
  HostEffects.fits (d:=⟨j.before,j.path,j.reads,j.writes,Route.missing.world j,fun _ => none⟩)
    (layout valid).1 (layout valid).2.1 cap

theorem decoded (ok : Verified f j d a s wire k) (cap : xs.length ≤ bodyCap) :
    decode (j.request xs).guest = .ok (s,xs) :=
  input_decoded _ (input ok.valid cap) cap s ok.text

theorem destination (ok : Verified f j d a s wire k) :
    ((Route.found d a).world j).parentAndLeaf s = .found d.obj := by
  simp [Route.world,Route.lookup,ok.text]

theorem ready (ok : Verified f j d (.opened h) s wire k) :
    HostEffects.Ready (j.sink f (.found d (.opened h))) d.obj := by
  obtain ⟨hold,g,_,mem,part⟩ := opened ok
  exact ⟨(layout ok.valid).1,(layout ok.valid).2.1,⟨s,ok.text,destination ok⟩,
    ⟨g,mem,part⟩,by simp [Job.sink,Route.world,Route.result,Destination.obj,hold.path,hold.key]⟩

def preamble (s : String) (d : Destination) :=
  checked s d.obj true ++ [Mediation.openUnix d.path]

def journal (j : Job) (z : Route) (xs : Bytes) (ts : List Turn) :=
  history (j.request xs) (z.world j) ts

theorem after_open (ok : Verified f j d (.opened h) s wire k) (cap : xs.length ≤ bodyCap)
    (ts) : journal j (.found d (.opened h)) xs ts =
      (preamble s d).map Entry.mediate ++
        .truncate d.obj :: (serve d.obj xs ts).events.map Entry.io := by
  have auth : (j.request xs).allows d.obj.path = true :=
    (grants j d xs).symm.trans ok.auth
  have op : ((Route.found d (.opened h)).world j).openUnix d.obj.path =
      .createdOrTruncated d.obj := (ready ok).opened
  simp only [journal,history,mediate,decoded ok cap,destination ok,auth,if_true,op,tail]
  rfl

theorem decline (ok : Verified f j d .denied s wire k) (cap : xs.length ≤ bodyCap) (ts) :
    let z := Route.found d .denied
    journal j z xs ts = (checked s d.obj false).map Entry.mediate ++ [.refused .denied true] ∧
    ∀ part, part <+: journal j z xs ts →
      observed (project f.names f.files) part = project f.names f.files ∧
      (∀ p, Entry.mediate (.openUnix p) ∉ part) := by
  have no : (j.request xs).allows d.obj.path = false := (grants j d xs).symm.trans ok.auth
  have eq := (denial (r:=j.request xs) (decoded ok cap) (destination ok)
    (fun hit => Bool.false_ne_true (no.symm.trans ((allows_iff ..).mpr hit))) ts
      (project f.names f.files)).1
  refine ⟨eq,?_⟩
  intro part cut
  change part <+: history _ _ _ at cut
  rw [eq] at cut
  refine ⟨?_,fun p mem => ?_⟩
  · rcases prefix_split cut with pre | ⟨ys,rfl,last⟩
    · exact before_open pre _
    · rw [observed_append,unchanged]
      rw [List.prefix_cons_iff] at last
      rcases last with rfl | ⟨tail,rfl,short⟩
      · rfl
      · simp at short; subst tail; rfl
  · have seen := cut.subset mem
    simp [checked] at seen

end WriteIdentity
