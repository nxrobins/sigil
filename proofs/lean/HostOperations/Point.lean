import HostOperations.Footprint
import ReadDisclosure.Witness

namespace HostOperations
open ReadRuntime CsvRead ReadProvider ReadDisclosure

variable {p : Program} {i : Input} {v : Reply}

/-- Every externally relevant use outside the metadata set needs an actual
    open attempt, including partial transfers and failed allocations. -/
theorem at_use (ok : Valid p i v) {j} (early : j <+: (i.exit v).journal)
    {u} (hit : u ∈ footprint j) (sensitive : u ∉ metadata) :
    ∃ name wire op obj, i.evidence = .resolved name wire (some op) ∧
      Allowed i.request ((i.host v).world i.request) name obj ∧
      sent i.request name obj <+: j ∧
      (∀ z, CsvRead.Event.received z ∉ visible (sent i.request name obj)) ∧
      (∀ n, CsvRead.Event.reply n ∉ visible (sent i.request name obj)) := by
  have attempt : ∃ name wire op, i.evidence = .resolved name wire (some op) := by
    apply Classical.byContradiction
    intro none
    exact sensitive (HostOperations.restricted ((ok.guarantees .disabled j early).2.2 none) u hit)
  obtain ⟨name,wire,op,eq⟩ := attempt
  have seen := ok.seen
  rw [eq] at seen
  obtain ⟨obj,allow,_,a,b,recv,done,_⟩ :=
    authorized seen (pageState i.config i.request i.arena)
  refine ⟨name,wire,op,obj,eq,allow,?_,recv,done⟩
  have issued : sent i.request name obj <+: (i.exit v).journal := a.trans b
  rcases List.prefix_or_prefix_of_prefix issued early with done | before
  · exact done
  let prior := ReadRuntime.checked i.request name obj true
  have gate : prior <+: sent i.request name obj := List.prefix_append ..
  have late : ¬ j <+: prior := by
    intro short
    have member : u ∈ footprint prior := (monotone short).subset hit
    apply sensitive
    have safe : ∀ x ∈ prior, harmless x = true := by
      simp [prior,ReadRuntime.checked,ReadRuntime.resolved,beginRead]
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact HostOperations.restricted safe _ member
  have sub := (List.prefix_or_prefix_of_prefix gate before).resolve_right late
  have lt : prior.length < j.length := by
    have ne : prior.length ≠ j.length := fun eq => late (sub.eq_of_length eq ▸ List.prefix_refl _)
    exact Nat.lt_of_le_of_ne sub.length_le ne
  have len : (sent i.request name obj).length = prior.length + 1 := by simp [sent,prior]
  have eq := before.eq_of_length (by have := before.length_le; omega)
  rw [eq]; exact List.prefix_refl _

/-- Refine authorization to the open handle and its contents throughout
    the supplied IO prefix, even on abort or a later failed transfer. -/
theorem on_handle (ok : Valid p i v) {name wire h es}
    (held : i.evidence = .resolved name wire (some (.held h es)))
    {cut} (early : cut <+: es) :
    ∃ obj base, Allowed i.request ((i.host v).world i.request) name obj ∧
      first obj.path i.request.roots = some base ∧ base <+: obj.path ∧ h.key = obj.key ∧
      (∀ changes, changes <+: i.fs.changes →
        ∃ trail, follow (applyEdits i.fs.table changes) i.fs.root obj.path = some trail ∧
          trail.key = h.key) ∧
      (∀ e ∈ cut, e.1 = h ∧ ∀ u ∈ (provider e.2).uses, u.permitted = true) ∧
      cut.flatMap ReadProvider.IO.payload <+: i.fs.source obj.key ∧
      ∃ state, ReadProvider.IO.run h (ReadProvider.IO.start (i.fs.source h.key)) cut = some state ∧
        ReadProvider.IO.Healthy state ∧ (∀ b, state.phase = .closed b → cut = es) := by
  have seen := ok.seen
  rw [held] at seen
  obtain ⟨obj,t,base,_,allow,_,key,root,part,stable,identity,all,
    q,run,health,kept,full,closed⟩ :=
    bound_handle seen (pageState i.config i.request i.arena) early
  exact ⟨obj,base,allow,root,part,key,
    fun _ sub => ⟨t,(stable _ sub).2,identity.trans key.symm⟩,
    fun e member => ⟨all _ member,(declared _).2⟩,
    ⟨q.rest,by rw [← kept,full]⟩,q,run,health,closed⟩

theorem denied (ok : Valid p i v) (no : Blocked i) {j}
    (early : j <+: (i.exit v).journal) :
    (∀ u ∈ footprint j, u ∈ metadata) ∧
    ReadStartup.empty.apply (ReadStartup.attempts i.config i.request ++ j) =
      ReadStartup.prepared i.config.writes i.request ∧
    i.signal v = .failure .forbidden := by
  obtain ⟨safe,same⟩ := protected_cut ok no _ early
  exact ⟨HostOperations.restricted safe,same,(denial_iff ok).mpr no⟩

end HostOperations
