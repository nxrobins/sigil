import ReadChannel.Service
namespace ReadChannel
open CsvRead ReadProvider

open ReadRuntime
variable {s : ReadStartup.Subject} {d : Scope} {q : State}
    {es : List ReadChannel.Event} {a : Arena} {expected ys : Bytes}

theorem required {trail} {plan : List IO.Progress} (admit : precheck s d = some trail)
    (good : ∀ x ∈ plan, IO.Progress.good x) (room : fits d a (IO.bytes plan))
    (paid : (IO.bytes plan).length < d.budget) (changes) :
    ∃ hist, assessClosed s d a (IO.bytes plan) (schedule d.pair changes plan true) =
      some (.guest (.ran hist
        ⟨.result (packed d.request.bump (header (IO.bytes plan)).length),
         (IO.bytes plan).length+1,(remember d.request.bump (IO.bytes plan)).reverse⟩
        (.ok (header (IO.bytes plan))))) := by
  have entered := accepted.mpr ⟨⟨_,admit⟩,drains good d.pair changes true⟩
  have enough : fits d a (sent (schedule d.pair changes plan true)) := by
    rw [produced]; exact room
  obtain ⟨hist,ret⟩ := completion entered rfl enough
  refine ⟨hist,?_⟩
  simpa only [produced,if_pos paid,Nat.min_eq_left paid,
    List.take_of_length_le (Nat.le_of_lt paid)] using ret

theorem wrong_input (no : sent es ≠ expected) (s d a) :
    assessClosed s d a expected es = none := by
  cases h : assessClosed s d a expected es with
  | none => rfl
  | some _ => exact False.elim (no (finished h).1)

theorem pending (ok : accept s d es = some q) {n} (wait : q.io.phase = .pending n)
    (expected a) : assessClosed s d a expected es = none ∧
      0 < n ∧ n ≤ 9223372036854775807 ∧ q.io.kept <+: sent es := by
  obtain ⟨_,l,u,_,pre⟩ := IO.outstanding (project (accepted.mp ok).2) (p:=d.path) wait
  refine ⟨?_,l,u,pre⟩
  cases h : assessClosed s d a expected es with
  | none => rfl
  | some _ =>
    obtain ⟨_,⟨_,_,eq,done⟩,_⟩ := finished h
    rw [ok] at eq; cases eq;rw [wait] at done;contradiction

theorem rebind {xs : List ReadChannel.Event} (ok : accept s d xs = some q)
    (live : active q.io.phase = true) (change tail a expected) :
    assessClosed s d a expected (xs ++ .edit change :: tail) =
      assessClosed s d a expected (xs ++ tail) := by
  simp only [assessClosed,edit_after_open ok live,image,history]
  simp [sent,observed,Event.sent,Event.observed]

theorem quiet {other : List ReadChannel.Event} {r : State}
    (left : accept s d es = some q) (right : accept s d other = some r)
    (done : q.io.phase = .closed true) (also : r.io.phase = .closed true)
    (same : sent es = sent other) (a) :
    assessClosed s d a (sent es) es = assessClosed s d a (sent other) other := by
  have one := recorded left done
  have two := recorded right also
  obtain ⟨pass,roots⟩ := approved left
  rw [match_source left done,match_source right also,consistent pass roots one,
    consistent pass roots two]
  have eq := (needs_seal (accepted.mp left).2 (.inl done)).2.2.trans
    (same.trans (needs_seal (accepted.mp right).2 (.inl also)).2.2.symm)
  simp [reply,eq]

end ReadChannel
