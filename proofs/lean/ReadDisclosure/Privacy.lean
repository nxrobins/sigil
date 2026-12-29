import ReadDisclosure.Filter

namespace ReadDisclosure
open CsvRead ReadRuntime ReadProvider

variable {p : Program} {i j : Input} {v w : Reply} {s : String} {wire xs : Bytes}

def Blocked (i : Input) := ∃ s wire, i.evidence = .resolved s wire none

theorem lookup_denied (ok : Valid p i v) :
    deniedAt (i.host v) i.request ↔ Blocked i := by
  constructor
  · rintro ⟨name,o,hit,no⟩
    have known : v.target = some (name,o) := ReadProvider.lookup.mp
      (show ((i.host v).world i.request).lookup name = some o from hit.2.2)
    have seen := ok.seen
    cases eq : i.evidence with
    | quiet | missing =>
      rw [eq] at seen
      simp only [observe] at seen
      split at seen
      · cases seen; cases known
      · contradiction
    | resolved name' raw attempt =>
      cases attempt with
      | none => exact ⟨_,_,eq⟩
      | some op =>
        rw [eq] at seen
        obtain ⟨_,path,_,_,_,_,act,reply⟩ := (ReadProvider.resolved.mp seen)
        rw [reply] at known
        cases known
        exact False.elim (Bool.false_ne_true (no.symm.trans (granted.mp act).1))
  · rintro ⟨name,raw,eq⟩
    have seen := ok.seen
    rw [eq] at seen
    obtain ⟨req,path,trail,_,_,_,act,reply⟩ := ReadProvider.resolved.mp seen
    obtain ⟨_,_,_,size,text⟩ := asked.mp req
    refine ⟨name,⟨path,trail.key⟩,⟨size,text,?_⟩,(ReadProvider.denied.mp act).1⟩
    exact (ReadProvider.lookup (r:=i.request) (a:=pageState i.config i.request i.arena)).mpr
      (by rw [reply])

theorem error_code (b res) :
    summarize b res = .failure .forbidden ↔ res = .error .forbidden := by
  cases res with
  | error e => cases e <;> simp [summarize,collapse]
  | data _ _ => simp only [summarize]; split <;> simp

theorem denial_iff (ok : Valid p i v) :
    i.signal v = .failure .forbidden ↔ Blocked i :=
  (error_code ..).trans ((forbidden ..).symm.trans (lookup_denied ok))

theorem event_iff (ok : Valid p i v) (m) :
    (check p i m).map View.events ≠ some [] ↔ m = .enabled ∧ Blocked i := by
  rw [emitted ok,Option.map_some,ne_eq,Option.some.injEq,← ne_eq,visible_iff,denial_iff ok]

theorem protected_cut (ok : Valid p i v) (blocked : Blocked i)
    (cut : Journal) (early : cut <+: (i.exit v).journal) :
    (∀ a ∈ cut, harmless a = true) ∧
      ReadStartup.empty.apply (ReadStartup.attempts i.config i.request ++ cut) =
        ReadStartup.prepared i.config.writes i.request := by
  apply ReadStartup.deny ok.ready (v.host i.arena) _ cut early
  intro name o allow
  obtain ⟨_,_,_,attempt⟩ := (open_iff ok.seen).mp ⟨name,o,allow⟩
  obtain ⟨_,_,stop⟩ := blocked
  rw [stop] at attempt; cases attempt

theorem blocked_same (left : Valid p i v) (right : Valid p j w)
    (x : Blocked i) (y : Blocked j) (m) :
    check p i m = check p j m := by
  rw [comparison left right,(denial_iff left).mpr x,(denial_iff right).mpr y]

theorem failed (ok : Valid p i v) {hist o} {why : Failure}
    (ran : i.run p = some (.guest (.ran hist o (.hostError why.code)))) :
    i.signal v = .failure why := by
  obtain ⟨_,_,_,eq,_,answer,_⟩ := ok.report
  rw [ran] at eq
  cases eq
  exact (injective ..).mp answer.symm

theorem unresolved (ok : Valid p i v) (absent : i.evidence = .missing s) :
    i.signal v = .failure .missing := by
  have req := ok.seen
  rw [absent] at req
  simp only [observe] at req
  split at req
  next q =>
    apply failed ok
    unfold Input.run
    rw [absent]
    exact Failures.missing ok.guest ok.roots q _ _
  · contradiction

theorem truncated (ok : Valid p i v) {h es o}
    (held : i.evidence = .resolved s wire (some (.held h es))) (stop : v.tx = .interrupted o xs) :
    xs = es.flatMap ReadProvider.IO.payload ∧ xs <+: i.fs.source o.key ∧
      i.signal v = .failure .missing := by
  have seen := ok.seen
  rw [held] at seen
  obtain ⟨bytes,early,ran⟩ := Failures.partial_read ok.guest ok.roots seen stop i.arena
  refine ⟨bytes,early,?_⟩
  apply failed ok
  unfold Input.run
  rw [held]; exact ran

theorem failed_open (ok : Valid p i v)
    (attempt : i.evidence = .resolved s wire (some .failed)) :
    i.signal v = .failure .missing := by
  have seen := ok.seen
  rw [attempt] at seen
  obtain ⟨_,_,ran⟩ := Failures.unopened ok.guest ok.roots seen i.arena
  apply failed ok
  unfold Input.run
  rw [attempt]; exact ran

end ReadDisclosure
