import ReadChannel.Refinement
namespace ReadChannel
open CsvRead ReadProvider

variable {p : Pair} {q r : State} {es xs : List Event}

theorem accounting (ok : run p initial es = some r) :
    IO.Healthy r.io ∧ (∀ e ∈ observed es, e.1 = p.reader) ∧
    r.io.kept = (observed es).flatMap IO.payload ∧
    r.io.kept ++ r.io.rest = sent es := by
  have eq := project ok
  obtain ⟨all,data,source⟩ := IO.chain eq
  have kept : r.io.kept = (observed es).flatMap IO.payload := data
  exact ⟨IO.healthy eq (by simp [IO.Healthy,IO.start]),all,kept,by rw [kept]; exact source⟩

theorem prefix_state (ok : run p initial es = some r) (cut : xs <+: es) :
    ∃ s, run p initial xs = some s ∧
      s.io.kept ++ s.io.rest = sent xs ∧ s.io.kept <+: r.io.kept ∧
      (∀ rec ∈ observed xs, rec.1 = p.reader) ∧
      (∀ n, s.io.phase = .pending n → 0 < n ∧ n ≤ 9223372036854775807) ∧
      (s.sealed = true → sent xs = sent es) ∧
      (∀ b, s.io.phase = .closed b → xs = es) := by
  obtain ⟨ys,rfl⟩ := cut
  rw [append,Option.bind_eq_some_iff] at ok
  obtain ⟨s,first,last⟩ := ok
  obtain ⟨health,all,_,sum⟩ := accounting first
  obtain ⟨closed,fwd⟩ := simulate last (tail:=[]) (fun _ => rfl)
  simp only [List.append_nil,extend_nil] at closed fwd
  refine ⟨s,first,sum,⟨_,(IO.chain fwd).2.1.symm⟩,all,health.2.2,?_,?_⟩
  · intro h
    simp [sent,List.flatMap_append,show ys.flatMap Event.sent = [] from closed h]
  intro b done
  rw [(released done last).1,List.append_nil]

theorem needs_seal (ok : run p initial es = some r)
    (done : r.io.phase = .closed true ∨ r.io.phase = .ended true) :
    r.sealed = true ∧ r.io.rest = [] ∧ r.io.kept = sent es := by
  have empty (ys : Bytes) (last : r.sealed = true → ys = []) : r.io.rest ++ ys = [] := by
    have valid := IO.healthy (simulate ok last).2 (by simp [IO.Healthy,initial,extend,IO.start])
    rcases done with yes|yes
    · exact valid.2.1 yes
    exact valid.1 yes
  have closed : r.sealed = true := by
    cases h : r.sealed with
    | true => rfl
    | false => have := empty [0] (by simp [h]);simp at this
  have eof := empty [] (fun _ => rfl)
  simp only [List.append_nil] at eof
  have sum := (accounting ok).2.2.2
  rw [eof,List.append_nil] at sum
  exact ⟨closed,eof,sum⟩

theorem wait_for_writer {n} (pending : q.io.phase = .pending n) (live : q.sealed = false)
    (h) : step p q (.read (h,.bytes [])) = none := by
  simp [step,pending,active,move,guard,live]

theorem after_release {b} (ok : run p initial es = some r) (done : r.io.phase = .closed b)
    (more : xs ≠ []) : run p initial (es ++ xs) = none := by
  rw [append,ok,Option.bind_some]
  cases h : run p r xs with
  | none => rfl
  | some _ => exact False.elim (more (released done h).1)

end ReadChannel
