import ResultWasm.Budget
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem Metered.path {o v xs b m s q t p} (h : Metered o v xs b m s q t p) :
    Path o v xs s q t := by
  induction h with
  | done | refuse => exact .nil
  | paid e _ _ ih => exact .cons e ih

theorem Metered.cut {o v xs b m s q t p} (h : Metered o v xs b m s q t p)
    (n : Nat) : ∃ u, Path o v xs s (q.take n) u ∧
      charged (observed (q.take n)) ≤ b ∧ reserved (observed (q.take n)) ≤ m ∧
      Metered o v xs (b - charged (observed (q.take n))) (m - reserved (observed (q.take n)))
        u (q.drop n) t p := by
  induction h generalizing n with
  | done =>
    simp only [List.take_nil,List.drop_nil]
    exact ⟨_,.nil,Nat.zero_le _,Nat.zero_le _,.done⟩
  | refuse step bad =>
    simp only [List.take_nil,List.drop_nil]
    exact ⟨_,.nil,Nat.zero_le _,Nat.zero_le _,.refuse step bad⟩
  | @paid b m s e t q u p step ok tail ih =>
    cases n with
    | zero => exact ⟨_,.nil,Nat.zero_le _,Nat.zero_le _,.paid step ok tail⟩
    | succ n =>
      obtain ⟨z,path,hb,hm,rest⟩ := ih n
      have c : charged (observed (e :: q.take n)) = credits e + charged (observed (q.take n)) ∧
          reserved (observed (e :: q.take n)) = reservation e + reserved (observed (q.take n)) := by
        cases e <;> simp [observed,charged,reserved,credits,reservation]
      simp only [List.take_succ_cons,List.drop_succ_cons,c.1,c.2]
      unfold afford at ok
      exact ⟨z,.cons step path,by omega,by omega,by simpa only [Nat.sub_sub] using rest⟩

theorem Metered.blocked {o v xs b m s q t e}
    (h : Metered o v xs b m s q t (some e)) :
    (∃ next, Step o v xs t e next) ∧
    ¬afford (b-charged (observed q)) (m-reserved (observed q)) e := by
  obtain ⟨u,_,_,_,rest⟩ := h.cut q.length
  rw [List.take_length,List.drop_length] at rest
  cases rest with
  | refuse step bad => exact ⟨⟨_,step⟩,bad⟩

theorem prefix_memory {o v xs b m q t p}
    (h : Metered o v xs b m (start o v xs) q t p) (n) :
    ∃ u, Path o v xs (start o v xs) (q.take n) u ∧
      u.arena.data = written (observed (q.take n)) ∧
      u.arena.bump = 1024 + xs.length + reserved (observed (q.take n)) ∧
      (∃ more, t.arena.data = u.arena.data ++ more) ∧ u.arena.bump ≤ t.arena.bump ∧
      charged (observed (q.take n)) ≤ b ∧ reserved (observed (q.take n)) ≤ m ∧
      Metered o v xs (b-charged (observed (q.take n))) (m-reserved (observed (q.take n)))
        u (q.drop n) t p := by
  obtain ⟨u,first,hb,hm,rest⟩ := h.cut n
  obtain ⟨finish,ptr⟩ := rest.path.updates
  exact ⟨u,first,first.updates.1,first.updates.2,⟨_,finish⟩,by omega,hb,hm,rest⟩

end ResultWasm
