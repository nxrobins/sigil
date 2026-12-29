import DirectoryHost.Contract

namespace DirectoryHost
open KeyValue (Resource output)
variable {pkg : Package} {w : World} {c : Call} {a : Attempt} {r : Resource}
  {d : Route} {v : View} {e : Evidence} {q : Permit} {b : Batch} {xs : List Event}

theorem once (ok : verify pkg w c a r e = some (d,v)) (cut : xs <+: e.events) :
    xs = e.events ∨ ∀ n, Event.reply n ∉ xs := by
  obtain ⟨_,_,_,_,_,eq,_⟩ := sound ok
  by_cases same : xs = e.events
  · exact .inl same
  right
  have lt := Nat.lt_of_le_of_ne cut.length_le (mt cut.eq_of_length same)
  rw [eq,List.length_append,List.length_singleton] at lt
  have pre : pending c r d <+: e.events := eq.symm ▸ List.prefix_append _ _
  cases List.prefix_or_prefix_of_prefix cut pre with
  | inl sub => exact fun _ => no_early sub
  | inr sub =>
    rw [← sub.eq_of_length_le (by omega)]
    exact before c r d

theorem prefix_entries (ok : verify pkg w c a r e = some (d,v)) (cut : xs <+: e.events) :
    entries xs <+: observations d := by
  obtain ⟨_,_,rfl,_⟩ := verified.mp ok
  rw [← counted c r d]
  exact List.IsPrefix.filterMap _ cut

theorem authorized_entry {h name}
    (ok : verify pkg w c a r e = some (d,v)) (cut : xs <+: e.events)
    (seen : (h,name) ∈ entries xs) :
    ∃ q b, d = .allowed q (.opened b) ∧ Authorized w c q ∧
      q.base <+: q.path ∧ h = b.handle ∧ h.key = q.trail.key ∧
      name ∈ b.names ∧ ReadProvider.clean name = true ∧
      (∀ edits, edits <+: w.edits →
        ReadProvider.follow (ReadProvider.applyEdits w.tree edits) w.root q.path = some q.trail) := by
  have obs := (prefix_entries ok cut).subset seen
  have route := (verified.mp ok).2.1
  match d with
  | .allowed q (.opened b) =>
    simp [observations] at obs
    obtain ⟨mem,rfl⟩ := obs
    obtain ⟨auth,_,safe,key,valid⟩ := opened.mp route
    exact ⟨_,_,rfl,auth,(mediated route).1,rfl,key.symm,mem,List.all_eq_true.mp valid _ mem,
      fun _ sub => ReadProvider.protected_prefix auth.2.2.2.2.2 safe sub⟩
  | .allowed _ .failed | .text _ | .exports | .denied .. | .missing _ => cases obs

theorem only_trace {name code n}
    (ok : verify pkg w c a r e = some (d,v))
    (seen : Event.traceExit name code n ∈ e.events) :
    name = "fs_list" ∧ code = -403 ∧ n = 0 ∧ v = fail c.input (-403) ∧
    ∃ s p, w.resolve s = some (ReadProvider.absolute p) ∧
      ReadProvider.first p w.roots = none ∧
      e.events = [.request c.arg,.resolve s,.check p none,
        .traceExit "fs_list" (-403) 0,.reply (-403)] := by
  obtain ⟨_,hit,rfl,rfl⟩ := verified.mp ok
  obtain ⟨⟨s,p,rfl⟩,rfl,rfl,rfl⟩ := (diagnostic c r d name code n).mp seen
  obtain ⟨_,_,res,_,grant⟩ := denied.mp hit
  exact ⟨rfl,rfl,rfl,rfl,s,p,res,grant,rfl⟩

theorem partial_failure (ok : verify pkg w c a r e = some (.allowed q (.opened b),v))
    (failed : b.eof = false) :
    v = fail c.input (-500) ∧
    e.events = [.request c.arg] ++ lead q ++ [.acquire b.handle] ++
      b.names.map (.entry b.handle) ++
      [.terminal b.handle false,.release b.handle,.reply (-500)] ∧
    entries e.events = b.names.map (b.handle,·) ∧ 60 ∉ e.blocks := by
  have no := (sound ok).2.2.2.2.1
  obtain ⟨_,_,rfl,rfl⟩ := verified.mp ok
  refine ⟨by simp [result,failed],?_,counted ..,?_⟩
  · simp [expected,history,pending,effects,collect,publish,failed,result,fail]
  · rw [no]; simp; grind

theorem oversized (h : verify pkg w c a r e = some (.allowed q (.opened b),v))
    (done : b.eof = true) (over : (render b.names).length > FileWrite.bodyCap) :
    v = fail c.input (-413) ∧
    e.events = [.request c.arg] ++ lead q ++ collect b ++ [.join (render b.names),.reply (-413)] ∧
    60 ∉ e.blocks := by
  have no := (sound h).2.2.2.2.1
  obtain ⟨_,_,rfl,rfl⟩ := verified.mp h
  rw [no]
  simp [result,done,output,over,expected,history,pending,effects,publish,fail,KeyValue.valueCap]

end DirectoryHost
