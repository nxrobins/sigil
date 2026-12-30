import ReadChannel.Open
namespace ReadChannel
open CsvRead ReadProvider

variable {s : ReadStartup.Subject} {d : Scope} {p : Pair} {q r : State}
    {es xs : List Event} {x : Event}

def Event.onPair (p : Pair) : Event → Prop
  | .read rec => rec.1 = p.reader
  | .send w xs => w = p.writer ∧ xs ≠ []
  | .seal w => w = p.writer
  | .edit _ => True

theorem bound_step (h : step p q x = some r) : x.onPair p := by
  unfold step at h
  split at h
  · cases x with
    | edit => trivial
    | «seal» => simp [move] at h; exact h.1.1
    | send => simp [move] at h; exact ⟨h.1.1,h.1.2.2.2⟩
    | read =>
      simp [move,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,yes,_⟩ := h
      exact (IO.transition yes).1
  contradiction

theorem bound_all (h : run p q es = some r) : ∀ e ∈ es, e.onPair p := by
  induction es generalizing q with
  | nil => simp
  | cons u us ih =>
    rw [cons,Option.bind_eq_some_iff] at h
    obtain ⟨mid,first,last⟩ := h
    exact List.forall_mem_cons.mpr ⟨bound_step first,ih last⟩

theorem every_prefix (ok : accept s d es = some r) (cut : xs <+: es) :
    ∃ q a, accept s d xs = some q ∧ precheck s d = some a ∧
      (∀ e ∈ xs, e.onPair d.pair) ∧ q.io.kept ++ q.io.rest = sent xs ∧
      q.io.kept <+: r.io.kept ∧
      (∀ n, q.io.phase = .pending n → 0 < n ∧ n ≤ 9223372036854775807) ∧
      d.pair.reader.key = a.key ∧ d.pair.writer.key = a.key ∧
      d.pair.reader.token ≠ d.pair.writer.token ∧ d.request.allows d.path = true ∧
      ∀ before, before <+: d.changes →
        follow (applyEdits d.table before) d.root d.path = some a := by
  obtain ⟨⟨a,gate⟩,valid⟩ := accepted.mp ok
  obtain ⟨q,head,sum,pre,_,wait,_⟩ := prefix_state valid cut
  exact ⟨q,a,accepted.mpr ⟨⟨a,gate⟩,head⟩,gate,bound_all head,sum,pre,wait,binding gate⟩

/-- An edit recorded after both endpoints have opened cannot redirect a
    transfer. The observation window ends at reader release. -/
theorem edit_after_open (head : accept s d xs = some q)
    (live : active q.io.phase = true) (change tail) :
    accept s d (xs ++ .edit change :: tail) = accept s d (xs ++ tail) := by
  obtain ⟨⟨a,grant⟩,valid⟩ := accepted.mp head
  simp [accept,grant,append,valid,cons,step,live,move]

theorem cannot_reopen (ok : accept s d es = some r) {b} (done : r.io.phase = .closed b)
    (more : xs ≠ []) : accept s d (es ++ xs) = none := by
  obtain ⟨⟨a,grant⟩,valid⟩ := accepted.mp ok
  simp [accept,grant,after_release valid done more]

end ReadChannel
