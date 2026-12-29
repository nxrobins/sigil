import WriteIdentity.Controls

namespace WriteIdentity
open FileWrite
open ReadProvider (follow edit)
open HostOperations.Witness (subject accepted exact_package)

variable {f : System} {j : Job} {e : Observation} {xs : Bytes}
  {d : Destination} {h : Handle} {log : List Ticket} {q : State}

theorem all_sessions (obs : observe f j e = some (.found d (.opened h)))
    (cap : xs.length ≤ bodyCap) (ts) :
    let response := serve d.obj xs ts
    screen subject f j e xs (tag h response.events) = some (d,h,.stopped response.status) ∧
    FileWrite.Stable (j.request xs) ((Route.found d (.opened h)).world j) ∧
    ∀ p, p <+: journal j (.found d (.opened h)) xs ts →
      ledger f.files p = f.files ∨
      ∃ bytes, bytes <+: xs ∧ ledger f.files p = put f.files h.key bytes := by
  obtain ⟨_,_,_,_,verified⟩ := found.mp obs
  refine ⟨passes.mpr ⟨⟨HostOperations.linked.mp accepted,cap,obs,?_⟩,?_⟩,stable obs,?_⟩
  · intro t mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · simpa [tag,List.map_map,Function.comp_def] using
      (show run d.obj (next xs) (serve d.obj xs ts).events =
        some (.stopped (serve d.obj xs ts).status) from conforms _ _ _)
  · intro p part
    rcases every_prefix verified cap part with pre | ⟨_,_,_,eq,bytes⟩
    · exact .inl pre.2
    · exact .inr ⟨_,bytes,eq⟩

/-- At every recorded namespace cut the binding after open reaches
    this lifetime and no other reachable path has its key. At each
    accepted transfer cut the projected and lifetime stores agree. -/
theorem correspondence {b} (ok : screen b f j e xs log = some (d,h,q)) :
    let es := log.map Ticket.event
    b = subject ∧ ∃ s, j.text = some s ∧
      (∀ edits, edits <+: f.changes →
        let t := edit (f.atCut edits) d.bind
        follow t f.root d.path = some ⟨h.key,d.trail.used ++ [d.slot]⟩ ∧
        ∀ p r, follow t f.root p = some r → r.key = h.key → p = d.path) ∧
      (∃ ts, es <+: (serve d.obj xs ts).events ∧
        fragment s d es <+: journal j (.found d (.opened h)) xs ts) ∧
      (let saved := ledger f.files (fragment s d es)
       saved h.key = some (writes es) ∧ writes es <+: xs ∧
       (∀ other, other ≠ h.key → saved other = f.files other) ∧
       project f.names saved = observed (project f.names f.files) (fragment s d es)) := by
  obtain ⟨admit,runs⟩ := passes.mp ok
  obtain ⟨s,_,_,_,verified⟩ := found.mp admit.observation
  obtain ⟨pkg,hold,_⟩ := scope ok
  obtain ⟨ts,part⟩ := realize _ _ _ _ runs
  obtain ⟨_,ret,saved,others,projected,_⟩ := state_at verified part
  refine ⟨pkg,s,verified.text,?_,⟨ts,part,?_⟩,saved,ret,others,projected⟩
  · intro edits sub
    obtain ⟨valid,hit⟩ := binding_at verified.loc hold sub
    exact ⟨hit,fun _ _ reach same => unique_path hold.index valid valid reach hit same⟩
  · rw [after_open verified admit.size]
    obtain ⟨tail,eq⟩ := part
    exact ⟨tail.map Entry.io,by simp [fragment,← eq]⟩

theorem mismatch {b} (changed : b ≠ subject) (f j e xs log ts) :
    screen b f j e xs log = none ∧ assess b f j e xs ts = none := by
  have no := Bool.eq_false_iff.mpr (mt (HostOperations.linked.trans (exact_package b)).mp changed)
  simp [screen,assess,guard,no]

open ReadProvider (Edit Tree applyEdits)
variable {edits : List Edit} {b : HostOperations.Package}

/-- Installing the selected binding commutes with every recorded
    change outside the protected slot. -/
theorem commutes (t : Tree) (opening : Edit) (stable : ∀ x ∈ edits, opening.slot ≠ x.slot) :
    applyEdits (edit t opening) edits = edit (applyEdits t edits) opening := by
  induction edits generalizing t with
  | nil => rfl
  | cons next more ih =>
    have separate := stable next (by simp)
    have swap : edit (edit t opening) next = edit (edit t next) opening := by
      funext slot
      by_cases changed : slot = opening.slot
      · subst slot
        simp [edit,separate]
      · simp [edit,changed]
    change applyEdits (edit (edit t opening) next) more = edit (applyEdits (edit t next) more) opening
    rw [swap]
    exact ih _ (fun y mem => stable y (by simp [mem]))

theorem checked_cut (ok : screen b f j e xs log = some (d,h,q))
    {part} (sub : part <+: log) : ∃ state, screen b f j e xs part = some (d,h,state) := by
  obtain ⟨a,ts,cut⟩ := possible.mp ⟨q,ok⟩
  exact possible.mpr ⟨⟨a.package,a.size,a.observation,fun t p => a.same t (sub.subset p)⟩,
    ts,sub.trans cut⟩

/-- Open after any prefix, then allow any further prefix of observed
    edits. At every accepted I/O cut the replacement is exact on each
    reachable path. Other objects keep their previous payloads. -/
theorem interleaved (ok : screen b f j e xs log = some (d,h,q)) {before after : List Edit}
    (sub : before ++ after <+: f.changes) :
    let live := applyEdits (edit (f.atCut before) d.bind) after
    follow live f.root d.path = some ⟨h.key,d.trail.used ++ [d.slot]⟩ ∧
    ∀ part, part <+: log → ∀ p a, follow live f.root p = some a → ∀ s,
      ledger f.files (fragment s d (part.map Ticket.event)) a.key =
        if p = d.path then some (writes (part.map Ticket.event)) else f.files a.key := by
  have hold := (scope ok).2.1
  have protectedSlot : ∀ x ∈ after, d.bind.slot ≠ x.slot := fun x mem =>
    hold.stable x (sub.subset (List.mem_append_right _ mem))
  have commute : applyEdits (edit (f.atCut before) d.bind) after =
      edit (f.atCut (before ++ after)) d.bind := by
    rw [commutes _ _ protectedSlot]
    simp [System.atCut,applyEdits,List.foldl_append]
  obtain ⟨_,_,_,routes,_⟩ := correspondence ok
  dsimp only
  rw [commute]
  obtain ⟨hit,onlyPath⟩ := routes _ sub
  refine ⟨hit,?_⟩
  intro part cut p trail reached s
  obtain ⟨_,pass⟩ := checked_cut ok cut
  rw [(scope pass).2.2.2.2.2]
  by_cases selected : p = d.path
  · subst p
    rw [hit] at reached
    cases reached
    simp [put]
  · exact (if_neg (mt (onlyPath p trail reached) selected)).trans (if_neg selected).symm

end WriteIdentity
