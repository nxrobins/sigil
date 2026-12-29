import StreamBudget.Guarantee
namespace StreamBudget.Simultaneous
open StreamLine StreamBudget
abbrev one := Tight.singleton
abbrev service : Schedule := fun _ => {}
theorem middle (n k : Nat) :
    requests (drive one service (2*n+3) k (List.replicate n 0) .read) = 2*n+3 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n+1)+3 = 2*n+3+1+1 by omega,drive,requests_append,turn_count]
    change 1 + requests (drive one service (2*n+3+1) (k+1) (List.replicate n 0)
      (.write [0] false)) = _
    rw [drive,requests_append,turn_count]
    change 1 + (1 + requests (drive one service (2*n+3) (k+1+1) (List.replicate n 0) .read)) = _
    rw [ih]; omega

theorem count (n : Nat) :
    requests (session one service (2*n+4) (List.replicate n 0)) = 2*n+4 := by
  rw [session,if_pos Tight.issued,drive,requests_append,turn_count]
  change 1 + requests (drive one service (2*n+3) 1 (List.replicate n 0) .read) = _
  rw [middle];omega

theorem equality {es more : List Event} {p : Policy} {s : State}
    (success : replay p es = some (.stop .ok)) (valid : replay p (es ++ more) = some s) : more = [] := by
  simp only [replay] at success valid
  rw [join,success,Option.bind_some] at valid
  cases more with
  | nil => rfl
  | cons e tail => rw [stopped] at valid;contradiction

theorem joint {i : Image} {b : Nat} (chk : checked i = true) (word : b < 2^64)
    (engine : Engine) (n credit : Nat) :
    (∀ p schedule source, Granted p → source.length = n →
      ∃ r, inspect i engine p b (session p schedule credit source) = some r ∧
        r.result = .normal (.stop .ok))
    ↔ 2*n+4 ≤ credit ∧ 2*n+1 ≤ b := by
  constructor
  · intro all
    obtain ⟨r,ok,done⟩ := all one service (List.replicate n 0) Tight.issued List.length_replicate
    obtain ⟨hit,enough⟩ := (success_iff ok).mp done
    have a : 2*n+4 ≤ credit := by
      apply Classical.byContradiction
      intro small
      have short : credit ≤ 2*n+4 := by omega
      have part : session one service credit (List.replicate n 0) <+:
          session one service (2*n+4) (List.replicate n 0) := by
        rw [← Nat.add_sub_of_le short]
        simp only [session,if_pos Tight.issued]
        exact extend ..
      obtain ⟨tail,eq⟩ := part
      have complete := (Tight.witness n).1
      rw [← eq] at complete
      have clear := equality hit complete
      rw [clear,List.append_nil] at eq
      have total := count n
      rw [←eq,session,if_pos Tight.issued] at total
      exact small (total ▸ limited ..)
    have stable : session one service credit (List.replicate n 0) =
        session one service (2*n+4) (List.replicate n 0) := by
      simp only [session,if_pos Tight.issued]
      rw [← Nat.add_sub_of_le a]
      exact stable_schedule Tight.issued (v:={}) (t:=.start) (rest:=List.replicate n 0)
        rfl service (by simp [rank]) 0 _
    rw [stable,Tight.no_cancel (Tight.witness n).1,(Tight.witness n).2.2] at enough
    exact ⟨a,enough⟩
  · rintro ⟨slots,fee⟩ p schedule source auth len
    subst n
    obtain ⟨r,ok,hit,_⟩ := StreamBudget.required chk auth word slots fee engine schedule
    exact ⟨r,ok,hit⟩
end StreamBudget.Simultaneous
