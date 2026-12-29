import ReadChannel.Extension
namespace ReadChannel
open CsvRead ReadProvider

variable {p : Pair} {q r : State} {e : Event} {es : List Event} {tail : Bytes}

theorem one (ok : step p q e = some r) (last : r.sealed = true → tail = []) :
    (q.sealed = true → e.sent ++ tail = []) ∧
    IO.run p.reader (extend q.io (e.sent ++ tail)) e.observed = some (extend r.io tail) := by
  unfold step at ok
  split at ok
  · cases e with
    | edit x =>
      cases ok
      exact ⟨last,rfl⟩
    | send w xs =>
      simp [move] at ok
      obtain ⟨⟨_,live,_⟩,rfl⟩ := ok
      exact ⟨by simp [live],by simp [Event.sent,Event.observed,IO.run,extend,List.append_assoc]⟩
    | «seal» w =>
      simp [move] at ok
      obtain ⟨⟨_,live,_⟩,rfl⟩ := ok
      exact ⟨by simp [live],rfl⟩
    | read rec =>
      simp [move,Option.bind_eq_some_iff] at ok
      obtain ⟨gate,u,ran,rfl⟩ := ok
      refine ⟨last,?_⟩
      have accept : rec.2 ≠ IO.Op.bytes [] ∨ q.sealed = true := by
        apply Classical.byContradiction
        intro bad
        simp [guard,bad] at gate
      have good := future ran (tail:=tail) (accept.imp_right last)
      simpa [IO.run,Event.sent,Event.observed] using good
  contradiction

/-- A valid finite prefix works with every future continuation until
    the last writer seals. No assumption about future bytes at a read. -/
theorem simulate (ok : run p q es = some r) (last : r.sealed = true → tail = []) :
    (q.sealed = true → sent es ++ tail = []) ∧
    IO.run p.reader (extend q.io (sent es ++ tail)) (observed es) = some (extend r.io tail) := by
  induction es generalizing q with
  | nil =>
    cases ok
    exact ⟨last,rfl⟩
  | cons x xs ih =>
    rw [cons,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,first,rest⟩ := ok
    obtain ⟨close,eq⟩ := ih rest
    obtain ⟨gone,init⟩ := one first close
    change (q.sealed = true → (x.sent ++ sent xs) ++ tail = []) ∧
      IO.run p.reader (extend q.io ((x.sent ++ sent xs) ++ tail))
        (x.observed ++ observed xs) = _
    rw [List.append_assoc,IO.split_run,init,Option.bind_some]
    exact ⟨gone,eq⟩

theorem project (ok : run p initial es = some r) :
    IO.run p.reader (IO.start (sent es)) (observed es) = some r.io := by
  have eq := (simulate ok (tail:=[]) (fun _ => rfl)).2
  rw [List.append_nil,extend_nil] at eq
  exact eq

end ReadChannel
