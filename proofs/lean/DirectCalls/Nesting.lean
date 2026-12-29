import DirectCalls.Client

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A well-nested trace certifies the exact argument/result contract of
-- every invoked function. A failed debit may cut through an open frame.
inductive Nested (g : Graph) : List Token → Prop where
  | nil : Nested g []
  | push {i x a tail} : lookup g i x = some a → Nested g a.events → Nested g tail →
    Nested g (.enter i x :: (a.events ++ .leave i a.value :: tail))

theorem tree {g book p a} (ok : Checked book p a)
    (h : ∀ i x b, book i x = some b → lookup g i x = some b ∧ Nested g b.events) :
    Nested g a.events := by
  induction ok with
  | ret => exact .nil
  | ask row _ ih =>
    obtain ⟨call,sub⟩ := h _ _ _ row
    exact .push call sub ih

theorem all_nested {l} (sound : Sound l) (i x a) (row : lookup l.graph i x = some a) :
    Nested l.graph a.events := by
  induction i using Nat.strongRecOn generalizing x a with
  | ind i ih =>
    simp only [lookup,Option.bind_eq_some_iff] at row
    obtain ⟨d,atIndex,hit⟩ := row
    apply tree (checkedRow (sound.localCheck i d atIndex) hit).2
    intro j arg b prior
    have lt : j < i := by
      apply Classical.byContradiction
      intro ne
      simp [lookup,List.getElem?_eq_none
        (show (l.graph.take i).length ≤ j by simp; omega)] at prior
    have full : lookup l.graph j arg = some b := by
      simpa [lookup,List.getElem?_take,lt] using prior
    exact ⟨full,ih j lt arg b full⟩

theorem nested {g d saved run} (h : Valid g d saved run) {x a}
    (row : d.spec.lookup x = some a) : Nested g a.events := by
  obtain ⟨l,_,sound,rfl,_⟩ := h.graph
  exact tree (h.preconditions _ _ row) fun i y w call =>
    ⟨call,all_nested sound i y w call⟩

theorem add_due (xs ys) : due (xs ++ ys) = due xs + due ys := by
  induction xs with
  | nil => simp [due]
  | cons t xs ih =>
    cases t <;> simp [due,ih] <;> omega

theorem balanced {g xs} (h : Nested g xs) : xs.length = 2 * due xs := by
  induction h with
  | nil => rfl
  | push row _ _ sub tail =>
    simp only [List.length_cons,List.length_append,due,add_due]
    omega

theorem call_bound {g d saved run} (h : Valid g d saved run) {x a}
    (row : d.spec.lookup x = some a) : a.value < 2^63 ∧ due a.events ≤ 2048 := by
  obtain ⟨v,n⟩ := (checkedRow h.proof row).1
  have := balanced (nested h row)
  exact ⟨v,by omega⟩

theorem exchange_clients {g u d e sa sb f k} (h : Valid g d sa f) (other : Valid u e sb k)
    (same : d.spec.rows = e.spec.rows) : f = k := by
  funext x s
  obtain ⟨l,_,valid,rfl,rfl⟩ := h.graph
  obtain ⟨r,_,second,rfl,rfl⟩ := other.graph
  by_cases lt : x < d.spec.rows.length
  · have row : d.spec.lookup x = some d.spec.rows[x] := List.getElem?_eq_getElem lt
    have also : e.spec.lookup x = some d.spec.rows[x] := by
      unfold Contract.lookup
      rw [←same]
      exact row
    rw [activation h.proof valid.realizes row,activation other.proof second.realizes also]
  rw [h.outside x (by omega),other.outside x (by rw [←same]; omega)]

end DirectCalls
