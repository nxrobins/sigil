import RecursiveWasm.Machine

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem append_steps (m p i j s) :
    steps m p (i+j) s =
      let (u,a) := steps m p i s
      let (t,b) := steps m p j u
      (t,a ++ b) := by
  induction i generalizing s with
  | zero => simp [steps]
  | succ i ih =>
    rw [Nat.succ_add,steps,steps]
    cases h : tick m p s with
    | none =>
      have stop : steps m p j s = (s,[]) := by cases j <;> simp [steps,h]
      simp [stop]
    | some z => simp [ih]

theorem Follows.join {m p s xs u ys t} (a : Follows m p s xs u)
    (b : Follows m p u ys t) : Follows m p s (xs ++ ys) t := by
  unfold Follows at *
  rw [List.length_append,append_steps,a]
  simp [b]

theorem Follows.idle {m p s} : Follows m p s [] s := rfl

theorem Follows.head {m p s e xs t} (h : Follows m p s (e::xs) t) :
    Running s ∧ ∃ u, tick m p s = some (e,u) ∧ Follows m p u xs t := by
  unfold Follows at h
  rw [List.length_cons,steps] at h
  cases seen : tick m p s with
  | none => simp [seen] at h
  | some z =>
    rcases z with ⟨a,u⟩
    rw [seen] at h
    have live : Running s := by cases s <;> first | trivial | contradiction
    cases tail : steps m p xs.length u with
    | mk w b =>
      simp only [tail,Prod.mk.injEq,List.cons.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨live,u,rfl,tail⟩

theorem Follows.early {m p s xs t} (h : Follows m p s xs t) (n) (lt : n < xs.length) :
    Running (steps m p n s).1 ∧ (steps m p n s).2 = xs.take n := by
  induction xs generalizing n s with
  | nil => simp at lt
  | cons e xs ih =>
    obtain ⟨live,u,seen,rest⟩ := h.head
    cases n with
    | zero => exact ⟨live,rfl⟩
    | succ n =>
      obtain ⟨a,b⟩ := ih rest n (Nat.lt_of_succ_lt_succ lt)
      simp [steps,seen,a,b]

theorem Follows.late {m p s xs t} (h : Follows m p s xs t)
    (stop : ¬Running t) (n) (ge : xs.length ≤ n) : steps m p n s = (t,xs) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
  have endAt : steps m p j t = (t,[]) := by
    cases j <;> cases t <;> first | rfl | exact (stop trivial).elim
  unfold Follows at h
  rw [append_steps,h]
  simp [endAt]

theorem Follows.cuts {m p s xs t} (h : Follows m p s xs t) (stop : ¬Running t) (n) :
    (steps m p n s).2 = xs.take n ∧
    (Running (steps m p n s).1 ↔ n < xs.length) ∧
    (xs.length ≤ n → (steps m p n s).1 = t) := by
  by_cases lt : n < xs.length
  · obtain ⟨a,b⟩ := h.early n lt
    exact ⟨b,iff_of_true a lt,fun ge => (Nat.not_le.mpr lt ge).elim⟩
  have ge := Nat.le_of_not_lt lt
  rw [h.late stop n ge]
  simp [List.take_of_length_le ge,stop,lt]
end RecursiveWasm
