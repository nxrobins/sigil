import StreamLine.Schedule

namespace StreamLine
variable {p : Policy} {v : View} {t : Task} {source rest : Bytes} {fuel : Nat}

theorem drive_ok (a : Granted p) (g : Good p v t) (r : Related source rest v)
    (enough : rank rest t ≤ fuel) (schedule : Schedule) (n : Nat) :
    let trace := drive p schedule fuel n rest t
    run p (.ready n t) trace = some (.stop .ok) ∧
      ∃ tail, Related source tail (trace.foldl note v) := by
  induction fuel generalizing n t v rest with
  | zero => cases t <;> simp [rank] at enough
  | succ k ih =>
    have valid := supplied g (schedule n) rest
    have follows := progress a g valid
    have data := related_step a r t (schedule n)
    simp only [drive,join,turn_checked valid,Option.bind_some,List.foldl_append,turn_view]
    cases next : advance t (delivered p (schedule n) rest t) with
    | none => exact ⟨rfl,_,data⟩
    | some u =>
      have drop := descends g next
      rw [next] at follows
      exact ih follows data (by omega) (n+1)

theorem exact_output {v : View} (complete : Complete v) (r : Related source rest v) :
    v.written = through source := by
  rw [complete.1,← r.1]
  by_cases h : 10 ∈ v.received
  · exact (through_found h rest).symm
  · have z := r.2 (complete.2 (by rw [complete.1,through_lf]; exact h))
    rw [z,List.append_nil]

/-- For every finite source, service partition and finite delay schedule.
    The conclusion requires success and relates the full source to actual I/O. -/
theorem required (a : Granted p) (schedule : Schedule)
    (enough : 2 * source.length + 4 ≤ fuel) :
    let es := session p schedule fuel source
    replay p es = some (.stop .ok) ∧ (view es).received <+: source ∧
    (view es).written = through source ∧ Success es ∧
    ∀ cut, cut <+: es → SoundPrefix p cut := by
  let es := session p schedule fuel source
  have r : Related source source {} := ⟨rfl,by simp [EndRead]⟩
  have g : Good p {} .start := rfl
  obtain ⟨tr,tail,rel⟩ := drive_ok a g r enough schedule 0
  have accepted : replay p es = some (.stop .ok) := by
    simpa only [es,replay,session,beginRun,if_pos a] using tr
  have real : Related source tail (view es) := by
    simpa only [es,view,session,if_pos a] using rel
  have ok := success accepted
  exact ⟨accepted,⟨tail,real.1⟩,exact_output ok.2 real,ok,fun _ => every_cut accepted⟩

/-- The number of requests excludes waiting. This is a protocol budget,
    separate from cooperative guest fuel and wall-clock time. -/
def requests (es : List Event) := (es.filter (fun e => match e with
  | .ask .. => true
  | _ => false)).length

theorem turn_count (q n op xs) : requests (turn q n op xs) = 1 := by
  simp [turn,requests]

theorem requests_append (a b) : requests (a ++ b) = requests a + requests b := by
  simp [requests]

theorem limited (p schedule fuel n rest t) :
    requests (drive p schedule fuel n rest t) ≤ fuel := by
  induction fuel generalizing n rest t with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [drive]
    simp only [requests_append,turn_count]
    split
    · exact Nat.succ_le_succ (Nat.zero_le k)
    · rw [Nat.add_comm]; exact Nat.succ_le_succ (ih ..)

theorem stable_schedule (a : Granted p) (g : Good p v t) (schedule : Schedule)
    (enough : rank rest t ≤ fuel) (n surplus) :
    drive p schedule (fuel + surplus) n rest t = drive p schedule fuel n rest t := by
  induction fuel generalizing n t v rest with
  | zero => cases t <;> simp [rank] at enough
  | succ k ih =>
    simp only [Nat.succ_add,drive]
    cases next : advance t (delivered p (schedule n) rest t) with
    | none => rfl
    | some u =>
      have h := progress a g (supplied g (schedule n) rest)
      rw [next] at h
      have drop := descends g next
      exact congrArg (_ ++ ·) (ih h (by omega) (n+1))

theorem request_bound (a : Granted p) (schedule : Schedule) (fuel : Nat) (source : Bytes) :
    requests (session p schedule fuel source) ≤ 2 * source.length + 4 := by
  rw [session,if_pos a]
  by_cases h : fuel ≤ 2 * source.length + 4
  · exact Nat.le_trans (limited ..) h
  let r := 2 * source.length + 4
  have tight : rank source .start ≤ r := Nat.le_refl _
  have e := stable_schedule a (v := {}) (t := .start) (rest := source) rfl schedule tight 0 (fuel-r)
  rw [Nat.add_sub_of_le (show r ≤ fuel by unfold r; omega)] at e
  rw [e]
  exact limited ..

end StreamLine
