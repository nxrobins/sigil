import ReadProvider.Observe

namespace ReadProvider
open CsvRead ReadRuntime

variable {c : ReadStartup.Config} {r : Request} {f : Installation} {b : Nat}
  {s : String} {wire : Bytes} {v : Reply} {e : Evidence} {o : Object} {a : Arena}

theorem lookup : ((v.host a).world r).lookup s = some o ↔ v.target = some (s,o) := by
  change (v.host a).lookup s = some o ↔ _
  simp only [Reply.host,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨name,x⟩,found,hit⟩
    split at hit
    · cases hit; rename_i same; rw [same]; exact found
    · contradiction
  · intro found
    exact ⟨(s,o),found,by simp⟩

theorem requested (target : v.target = some (s,o)) :
    ((v.host a).world r).fetch o.path = v.tx := by
  change (v.host a).fetch o.path = _
  simp [Reply.host,target]

theorem stable (seen : observe f c r b e = some v) (a) : Stable ((v.host a).world r) r := by
  intro name found actual _ hit _ opened
  have id := lookup.mp hit
  rw [requested id] at opened
  obtain ⟨_,unique⟩ := identified seen opened
  rw [id] at unique
  exact (Prod.mk.inj (Option.some.inj unique)).2.symm

/-- In the successful case the observation itself supplies the exact path
    and identity used by the old host machine. -/
def Requested (f : Installation) (c : ReadStartup.Config) (r : Request)
    (b : Nat) (e : Evidence) (v : Reply) (s : String) (o : Object) :=
  ∃ wire trail op, e = .resolved s wire (some op) ∧ query c r b = some s ∧
    parse wire = some o.path ∧ follow f.table f.root o.path = some trail ∧
    o.key = trail.key ∧ r.allows o.path = true ∧ transfer f o.path trail op = some v.tx ∧
    v.target = some (s,o)

theorem permitted (seen : observe f c r b e = some v) :
    Allowed r ((v.host a).world r) s o ↔ Requested f c r b e v s o := by
  constructor
  · intro permit
    have eq := lookup.mp permit.resolved
    have grant := (allows_iff ..).mpr permit.root
    cases e with
    | quiet | missing =>
      simp only [observe] at seen
      split at seen <;> cases seen
      cases eq
    | resolved name wire attempt =>
      obtain ⟨asked,p,trail,t,part,hit,act,rfl⟩ := resolved.mp seen
      cases eq
      cases attempt with
      | none =>
        have no := (denied.mp act).1
        exact False.elim (Bool.false_ne_true (no.symm.trans grant))
      | some op => exact ⟨wire,trail,op,rfl,asked,part,hit,rfl,grant,(granted.mp act).2,rfl⟩
  · rintro ⟨_,_,_,_,req,_,_,_,grant,_,target⟩
    obtain ⟨_,_,_,bound,text⟩ := asked.mp req
    exact ⟨bound,text,lookup.mpr target,(allows_iff ..).mp grant⟩

theorem open_iff (seen : observe f c r b e = some v) :
    (∃ s o, Allowed r ((v.host a).world r) s o) ↔
      ∃ name wire op, e = .resolved name wire (some op) := by
  constructor
  · rintro ⟨s,o,ok⟩
    obtain ⟨wire,_,op,eq,_⟩ := (permitted seen).mp ok
    exact ⟨s,wire,op,eq⟩
  · rintro ⟨s,wire,op,rfl⟩
    obtain ⟨req,p,trail,t,part,hit,act,rfl⟩ := resolved.mp seen
    exact ⟨s,⟨p,trail.key⟩,(permitted (resolved.mpr
      ⟨req,p,trail,t,part,hit,act,rfl⟩)).mpr
      ⟨wire,trail,op,rfl,req,part,hit,rfl,(granted.mp act).1,(granted.mp act).2,rfl⟩⟩

theorem only_mediation (seen : observe f c r b e = some v)
    (no : ¬∃ name wire op, e = .resolved name wire (some op)) (a) :
    ∀ j, j <+: (path (v.host a) r).exit.journal → ∀ action ∈ j, harmless action = true := by
  exact stop_before_read (fun s o ok => no ((open_iff seen).mp ⟨s,o,ok⟩))

end ReadProvider
