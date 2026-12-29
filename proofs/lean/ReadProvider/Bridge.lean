import ReadProvider.Mediation

namespace ReadProvider
open CsvRead ReadRuntime

/-- Authorization must precede the actual read and every pending prefix.
    This includes the observation of a failed open with no payload. -/
theorem authorized {f c r b s wire op v}
    (seen : observe f c r b (.resolved s wire (some op)) = some v) (a : Arena) :
    ∃ o, Allowed r ((v.host a).world r) s o ∧
      Requested f c r b (.resolved s wire (some op)) v s o ∧
      sent r s o <+: obtained r s o v.tx ∧
      obtained r s o v.tx <+: (path (v.host a) r).exit.journal ∧
      (∀ z, Event.received z ∉ visible (sent r s o)) ∧
      (∀ n, Event.reply n ∉ visible (sent r s o)) ∧
      (∀ j, j <+: (path (v.host a) r).exit.journal →
        Safe r ((v.host a).world r) (visible j)) := by
  obtain ⟨name,o,ok⟩ := (open_iff (a:=a) seen).mpr ⟨s,wire,op,rfl⟩
  have req := (permitted seen).mp ok
  obtain ⟨_,_,_,eq,query,_,_,_,_,_,id⟩ := req
  cases eq
  have mark := pending ok
  have same : (v.host a).fetch o.path = v.tx := requested (a:=a) (r:=r) id
  dsimp only at mark
  rw [same] at mark
  exact ⟨o,ok,(permitted seen).mp ok,mark.1,mark.2.1,mark.2.2.2.2.2,mark.2.2.2.2.1,
    fun _ cut => ReadRuntime.safe (asked.mp query).1 (stable seen a) cut⟩

theorem bound_handle {f c r b s wire h es v}
    (seen : observe f c r b (.resolved s wire (some (.held h es))) = some v)
    (a : Arena) {xs} (early : xs <+: es) :
    ∃ o trail base parent, Allowed r ((v.host a).world r) s o ∧
      parse wire = some o.path ∧ h.key = o.key ∧
      first o.path r.roots = some base ∧ base <+: o.path ∧
      (∀ before, before <+: f.changes →
        follow (applyEdits f.table before) f.root base = some parent ∧
        follow (applyEdits f.table before) f.root o.path = some trail) ∧
      trail.key = o.key ∧ (∀ e ∈ xs, e.1 = h) ∧
      (∃ q, IO.run h (IO.start (f.source h.key)) xs = some q ∧ IO.Healthy q ∧
        q.kept = xs.flatMap IO.payload ∧ q.kept ++ q.rest = f.source o.key ∧
        ∀ b, q.phase = .closed b → xs = es) := by
  obtain ⟨o,ok,req,_⟩ := authorized seen a
  obtain ⟨_,trail,_,eq,_,decoded,hit,key,grant,transfer,_⟩ := req
  cases eq
  have has := (grants r o.path).trans grant
  obtain ⟨base,selected⟩ := Option.isSome_iff_exists.mp has
  have sub := (chosen selected).1
  obtain ⟨parent,_,_,uniform⟩ := ancestor (es:=f.changes) hit sub
  obtain ⟨safe,_,_⟩ := (held hit).mp transfer
  obtain ⟨full,current,all,proof⟩ := before_reply hit transfer early
  refine ⟨o,trail,base,parent,ok,decoded,current.trans key.symm,selected,sub,
    fun _ cut => ⟨uniform _ cut safe,full _ cut⟩,key.symm,all,?_⟩
  rw [key]
  exact proof

theorem interrupted {f c r b s wire h es v o xs}
    (seen : observe f c r b (.resolved s wire (some (.held h es))) = some v)
    (stop : v.tx = .interrupted o xs) (a : Arena) :
    xs = es.flatMap IO.payload ∧ xs <+: f.source o.key ∧
    (path (v.host a) r).exit.raw = -404 ∧
    (path (v.host a) r).exit.journal =
      (emit (obtained r s o v.tx) (.error .io)).journal := by
  obtain ⟨x,ok,req,_⟩ := authorized seen a
  obtain ⟨_,trail,_,eq,_,_,hit,key,_,tx,id⟩ := req
  cases eq
  rw [stop] at tx
  have valid := (held hit).mp tx
  rcases (IO.result valid.2.2).2 with ⟨bad,_⟩ | ⟨yes,sub⟩
  · contradiction
  have same : (v.host a).fetch x.path = v.tx := requested (a:=a) (r:=r) id
  have matchObj : o = x := by
    have law := object hit tx (actual:=o) rfl
    rw [law,← key]
  cases matchObj
  rw [ReadRuntime.authorized ok,same,stop]
  obtain ⟨obj,content⟩ := Transfer.interrupted.inj yes
  have k := congrArg Object.key obj
  exact ⟨content,by rw [content,k]; exact sub,rfl,rfl⟩

end ReadProvider
