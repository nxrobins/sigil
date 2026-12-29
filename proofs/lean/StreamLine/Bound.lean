import StreamLine.Completion

namespace StreamLine
variable {p : Policy} {source : Bytes} {schedule : Schedule}

theorem extend (p schedule fuel n rest t extra) :
    drive p schedule fuel n rest t <+: drive p schedule (fuel+extra) n rest t := by
  induction fuel generalizing n rest t with
  | zero => simp [drive]
  | succ k ih =>
    simp only [Nat.succ_add,drive]
    split
    · exact List.prefix_rfl
    · rename_i next _
      obtain ⟨suffix,h⟩ := ih (n+1) (remaining rest t (delivered p (schedule n) rest t)) next
      exact ⟨suffix,by rw [List.append_assoc,h]⟩

theorem bounded_cut (a : Granted p) (schedule : Schedule) (fuel : Nat) (source : Bytes) :
    let es := session p schedule fuel source
    (∃ s, replay p es = some s) ∧ ∀ c, c <+: es → SoundPrefix p c := by
  have good := required a schedule (source := source)
    (show 2 * source.length + 4 ≤ fuel + (2 * source.length + 4) by omega)
  have cut : session p schedule fuel source <+:
      session p schedule (fuel+(2*source.length+4)) source := by
    simp only [session,if_pos a]
    exact extend ..
  refine ⟨?_,fun _ sub => every_cut good.1 (sub.trans cut)⟩
  obtain ⟨suffix,h⟩ := cut
  have ok := good.1
  rw [← h] at ok
  obtain ⟨s,pre,_⟩ := split_run ok
  exact ⟨s,pre⟩

theorem turn_length (q n op xs) :
    (turn q n op xs).length = 3 + q.before + q.after := by
  simp [turn]; omega

theorem bounded_waits {d : Nat} (progressing : ∀ k, (schedule k).before + (schedule k).after ≤ d)
    (p fuel n rest t) :
    let es := drive p schedule fuel n rest t
    es.length ≤ requests es * (3+d) := by
  induction fuel generalizing n rest t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [drive,List.length_append,turn_length,requests_append,turn_count,
      Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add
    · have := progressing n; omega
    · split
      · exact Nat.zero_le _
      · exact ih ..

theorem event_bound {d : Nat} (a : Granted p)
    (progressing : ∀ k, (schedule k).before + (schedule k).after ≤ d) (fuel source) :
    (session p schedule fuel source).length ≤ (2 * source.length + 4) * (3+d) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right (3+d) (request_bound a schedule fuel source))
  rw [session,if_pos a]
  exact bounded_waits progressing ..

theorem read_choice (p : Policy) {xs : Bytes} (part : xs <+: source)
    (bounded : xs.length ≤ p.capacity) (zero : xs = [] → source = []) :
    ∃ q, delivered p q source .read = xs := by
  by_cases h : xs = []
  · exact ⟨{},by simp [delivered,h,zero h]⟩
  have pos := List.length_pos_iff.mpr h
  refine ⟨⟨xs.length-1,0,0⟩,?_⟩
  simp only [delivered,Nat.sub_add_cancel pos,Nat.min_eq_right bounded]
  exact (List.prefix_iff_eq_take.mp part).symm

theorem write_choice {xs offer : Bytes} (part : xs <+: offer) (pos : xs ≠ []) (f rest) :
    ∃ q, delivered p q rest (.write offer f) = xs := by
  refine ⟨⟨xs.length-1,0,0⟩,?_⟩
  simp only [delivered,Nat.sub_add_cancel (List.length_pos_iff.mpr pos)]
  exact (List.prefix_iff_eq_take.mp part).symm

end StreamLine
