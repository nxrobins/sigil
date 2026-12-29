import WriteShim.Binding

namespace WriteShim
open FileWrite
open ReadHelpers (Done)

variable {b : Package} {i : Session} {out : Done Frame}
  {d : WriteIdentity.Destination} {h : WriteIdentity.Handle}

theorem authority (pass : run b i = some out) {cut}
    (part : cut <+: out.state.log) (files : Files) :
    ∃ z, i.route = some z ∧
      (∀ a ∈ cut, ∀ u ∈ (kind a).uses, u.permitted = true) ∧
      (observed files (erase cut) = files ∨
        OpenCut (i.job.request i.body) (z.world i.job) (erase cut) files) ∧
      (∀ p, openingAt p ∈ cut →
        ∃ name o g, p = o.path ∧ (z.world i.job).parentAndLeaf name = .found o ∧
          ReadProvider.first p i.job.writes = some g ∧ g ∈ i.job.writes ∧ g <+: p ∧
          opening name o <+: cut) := by
  obtain ⟨_,_,z,obs,rfl⟩ := admitted.mp pass
  obtain ⟨rel,stable⟩ := machine obs
  obtain ⟨uses,guarded,_⟩ := any_cut rel part stable files
  rw [Session.call,prepared] at guarded
  refine ⟨z,obs,uses,guarded,fun p mem => ?_⟩
  obtain ⟨s,o,_,g,path,_,found,first,valid,sub,prior⟩ := at_use (c:=i.call z) part mem
  exact ⟨s,o,g,path,found,first,valid,sub,prior⟩

theorem denied (pass : run b i = some out) (none : i.job.writes = []) (files : Files)
    {cut} (part : cut <+: out.state.log) :
    observed files (erase cut) = files ∧ ∀ p, openingAt p ∉ cut := by
  have a := authority pass part files
  obtain ⟨_,_,z,obs,rfl⟩ := admitted.mp pass
  refine ⟨FileWrite.no_write_grant (r:=i.job.request i.body) none
    (project_cut (machine obs).1 part) files,fun p mem => ?_⟩
  obtain ⟨_,_,_,_,_,_,hit,_⟩ := a.choose_spec.2.2.2 p mem
  simp [none] at hit

theorem effects (pass : run b i = some out)
    (opened : i.route = some (.found d (.opened h))) :
    let a := serve d.obj i.body i.turns
    let saved := WriteIdentity.ledger i.fileSystem.files (erase out.state.log)
    WriteIdentity.screen b.parent i.fileSystem i.job i.observation i.body
      (WriteIdentity.tag h a.events) = some (d,h,.stopped a.status) ∧
    saved = WriteIdentity.put i.fileSystem.files h.key (writes a.events) ∧
    (∀ cut, cut <+: out.state.log →
      let store := WriteIdentity.ledger i.fileSystem.files (erase cut)
      store = i.fileSystem.files ∨
      ∃ bytes, bytes <+: i.body ∧ store = WriteIdentity.put i.fileSystem.files h.key bytes) ∧
    (Progressing i.turns → saved h.key = some i.body) ∧
    (a.status ≠ .ok → diagnostics out.state.log = [(-500,0)] ∧
      writes a.events <+: i.body ∧ writes a.events ≠ i.body) := by
  obtain ⟨rfl,cap,z,obs,rfl⟩ := admitted.mp pass
  cases Option.some.inj (obs.symm.trans opened)
  have rel := (machine opened).1
  obtain ⟨pass,_,frame⟩ := WriteIdentity.all_sessions opened cap i.turns
  obtain ⟨s,w,k,_,v⟩ := WriteIdentity.found.mp opened
  have journal := rel.1
  have exits := rel.2.2.1
  rw [Session.call,prepared] at journal exits
  have saved := (WriteIdentity.scope pass).2.2.2.2.2 s
  simp [WriteIdentity.tag,List.map_map,Function.comp_def] at saved
  dsimp only [Result.done]
  rw [Session.call,journal]
  have post : WriteIdentity.ledger i.fileSystem.files
      (WriteIdentity.journal i.job (.found d (.opened h)) i.body i.turns) =
      WriteIdentity.put i.fileSystem.files h.key (writes (serve d.obj i.body i.turns).events) := by
    rw [WriteIdentity.after_open v cap]; exact saved
  refine ⟨pass,post,?_,?_,?_⟩
  · intro cut sub
    have before := project_cut rel sub
    rw [Session.call,prepared] at before
    exact frame _ before
  · intro progress
    have all := (WriteIdentity.full (HostOperations.linked.mp HostOperations.Witness.accepted)
      opened cap progress).2
    exact congrFun all h.key |>.trans (if_pos rfl)
  · intro bad
    have au := HostEffects.permitted (WriteIdentity.ready v) cap
    have op := (WriteIdentity.ready v).opened
    have err := FileWrite.no_rollback (FileWrite.admitted au op) bad (fun _ => none)
    obtain ⟨_,_,_,_,_,_,slice⟩ := FileWrite.decoded.mp (WriteIdentity.decoded v cap)
    have length := (exact_copy slice).2.2.1
    change i.body.length = (prepare i.job (.found d (.opened h)) i.body i.turns).request.guest.body.len.toInt.toNat at length
    rw [← length] at exits
    exact ⟨exits.trans err.2.1,err.2.2.1,err.2.2.2.1⟩

end WriteShim
