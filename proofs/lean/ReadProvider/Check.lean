import ReadProvider.Bridge

namespace ReadProvider
open CsvRead ReadRuntime
open ReadStartup (Subject Config)

def rootsOK (r : Request) := !r.category || r.roots.all normal

def pageState (c : Config) (r : Request) (a : Arena) :=
  {a with pages := (ReadStartup.prepared c.writes r).pages}

/-- Observe the one fixed guest under the previous exact subject check.
    An activity record on a path that was never reached is invalid.
    No check here grants authority or performs an operating system call. -/
def assess (s : Subject) (f : Installation) (c : Config) (r : Request)
    (a : Arena) (b : Nat) (e : Evidence) : Option ReadStartup.Result :=
  if ReadStartup.accepts s && rootsOK r then
    (observe f c r b e).bind fun v => ReadStartup.launch s c r (v.host a) b
  else none

variable {s : Subject} {c : Config} {f : Installation} {r : Request} {b : Nat}
    {e : Evidence} {v : Reply} {a : Arena} {xs : Bytes}

theorem mismatch (no : s ≠ ReadStartup.canonical) (f c r a b e) :
    assess s f c r a b e = none := by
  simp [assess,Bool.eq_false_iff.mpr (mt ReadStartup.exact.mp no)]

theorem refused (pass : ReadStartup.accepts s = true) (cat : r.category = false) (f c a b) :
    assess s f c r a b e = if e = .quiet then some (.guest .refused) else none := by
  have empty : query c r b = none := by simp [query,cat]
  cases e <;> simp [assess,pass,rootsOK,cat,observe,empty,ReadStartup.refused pass cat]

theorem checked {out} : assess s f c r a b e = some out ↔
    s = ReadStartup.canonical ∧ rootsOK r = true ∧
    ∃ v, observe f c r b e = some v ∧ ReadStartup.launch s c r (v.host a) b = some out := by
  rw [← ReadStartup.exact]
  unfold assess
  cases pass : ReadStartup.accepts s <;> cases roots : rootsOK r <;>
    simp [Option.bind_eq_some_iff]

theorem consistent (pass : ReadStartup.accepts s = true) (normalRoots : rootsOK r = true)
    (seen : observe f c r b e = some v) (a) :
    assess s f c r a b e = ReadStartup.launch s c r (v.host a) b := by
  simp [assess,pass,normalRoots,seen]

/-- The resource condition for writing the returned bytes, evaluated
    against the page count derived from startup. -/
def CanDeliver (f : Installation) (c : Config) (r : Request) (a : Arena) (b : Nat)
    (e : Evidence) (v : Reply) (xs : Bytes) : Prop :=
  ∃ name wire h events o,
    e = .resolved name wire (some (.held h events)) ∧ query c r b = some name ∧
    v.target = some (name,o) ∧
    v.tx = .complete o xs ∧ h.key = o.key ∧ xs = f.source o.key ∧
    events.flatMap IO.payload = xs ∧ xs.length ≤ fileLimit ∧
    (allocate (pageState c r a) r.bump xs.length).status = .written

theorem storage {name o} (allow : Allowed r ((v.host a).world r) name o)
    (tx : v.tx = .complete o xs) :
    ((v.host a).world r).store = (allocate a r.bump xs.length).status := by
  have grant := (allows_iff ..).mpr allow.root
  have hit : (v.host a).lookup name = some o := allow.resolved
  have data : (v.host a).fetch o.path = .complete o xs :=
    (requested (r:=r) (a:=a) (lookup.mp allow.resolved)).trans tx
  simp [Host.world,allow.decoded,hit,grant,data]
  rfl

theorem delivery (seen : observe f c r b e = some v) :
    Delivered r ((v.host (pageState c r a)).world r) xs ↔ CanDeliver f c r a b e v xs := by
  constructor
  · rintro ⟨_,⟨s,o,ok,data⟩,limit,works⟩
    obtain ⟨wire,trail,op,eq,query,_,hit,key,_,act,target⟩ := (permitted seen).mp ok
    rw [requested target] at data
    rw [storage ok data] at works
    rw [data] at act
    obtain ⟨_,source,h,es,rfl,all⟩ := authentic hit act
    have id := (held hit).mp act
    exact ⟨s,wire,h,es,o,eq,query,target,data,id.2.1.trans key.symm,by rw [key]; exact source,
      all,limit,works⟩
  · rintro ⟨s,wire,h,es,o,rfl,_,target,tx,_,_,_,limit,works⟩
    obtain ⟨x,ok,req,_⟩ := authorized seen (pageState c r a)
    obtain ⟨_,_,_,_,q,_,_,_,_,_,eq⟩ := req
    rw [target] at eq
    cases eq
    refine ⟨(asked.mp q).1,⟨s,o,ok,?_⟩,limit,?_⟩
    · exact (requested target).trans tx
    · rw [storage ok tx]
      exact works

end ReadProvider
