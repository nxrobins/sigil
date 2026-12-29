import ReadProvider.Service

namespace ReadProvider
open CsvRead ReadRuntime

/-- The key space is fixed across the observations. Source is a regular
    file snapshot for a particular lifetime, never an advertised length. -/
structure Installation where
  root : Nat
  table : Tree
  changes : List Edit
  source : Nat → Bytes

inductive Open where
  | failed
  | held (handle : IO.Handle) (events : List IO.Record)
  deriving DecidableEq, Repr

def transfer (f : Installation) (p : Path) (trail : Trail) : Open → Option Transfer
  | .failed => some .unopened
  | .held h es => do
    guard (apart trail f.changes)
    let now ← follow (applyEdits f.table f.changes) f.root p
    guard (h.key = now.key)
    IO.replay p h (f.source h.key) es

variable {f : Installation} {p : Path} {trail : Trail} {h : IO.Handle}
  {es : List IO.Record} {t : Transfer}

theorem held (origin : follow f.table f.root p = some trail) :
    transfer f p trail (.held h es) = some t ↔
      apart trail f.changes = true ∧ h.key = trail.key ∧
        IO.replay p h (f.source h.key) es = some t := by
  cases safe : apart trail f.changes with
  | false => simp [transfer,guard,safe]; intro eq; cases eq
  | true =>
    have same := protected_prefix origin safe (List.prefix_refl _)
    by_cases matchKey : h.key = trail.key
    · simp [transfer,guard,safe,same,matchKey]
    · simp [transfer,guard,safe,same,matchKey]; intro eq; cases eq

theorem object {op} (origin : follow f.table f.root p = some trail)
    (ok : transfer f p trail op = some t) {actual} (opened : t.opened = some actual) :
    actual = ⟨p,trail.key⟩ := by
  cases op with
  | failed => cases ok; cases opened
  | held h es =>
    obtain ⟨_,key,valid⟩ := (held origin).mp ok
    rw [(IO.result valid).1,key] at opened
    exact (Option.some.inj opened).symm

theorem before_reply (origin : follow f.table f.root p = some trail)
    (ok : transfer f p trail (.held h es) = some t)
    {xs} (early : xs <+: es) :
    (∀ before, before <+: f.changes →
      follow (applyEdits f.table before) f.root p = some trail) ∧
    h.key = trail.key ∧ (∀ e ∈ xs, e.1 = h) ∧
    ∃ q, IO.run h (IO.start (f.source h.key)) xs = some q ∧ IO.Healthy q ∧
      q.kept = xs.flatMap IO.payload ∧ q.kept ++ q.rest = f.source trail.key ∧
      (∀ b, q.phase = .closed b → xs = es) := by
  obtain ⟨safe,key,valid⟩ := (held origin).mp ok
  obtain ⟨last,ran,_⟩ := Option.bind_eq_some_iff.mp valid
  obtain ⟨q,run,health,bytes,_,full,all,stop⟩ := IO.cut ran early
  exact ⟨fun _ cut => protected_prefix origin safe cut,key,all,
    q,run,health,bytes,by rw [full,key],stop⟩

theorem authentic {op xs actual} (origin : follow f.table f.root p = some trail)
    (ok : transfer f p trail op = some (.complete actual xs)) :
    actual = ⟨p,trail.key⟩ ∧ xs = f.source trail.key ∧
    ∃ h es, op = .held h es ∧ es.flatMap IO.payload = xs := by
  cases op with
  | failed => cases ok
  | held h es =>
    obtain ⟨_,key,valid⟩ := (held origin).mp ok
    rcases (IO.result valid).2 with ⟨eq,full⟩ | ⟨eq,_⟩
    · cases eq
      exact ⟨by rw [key],by rw [key],h,es,rfl,full⟩
    · contradiction

end ReadProvider
