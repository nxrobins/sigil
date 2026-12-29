import HttpExchange.Listing

namespace HttpExchange.Listing
open HttpHost
open HttpWatch (Job)

abbrev Leg := Flight × Reply

def legs (t : Tape) : List Leg := t.closed ++ t.live.toList.map (·,Reply.pending)

def code (j : Job) (x : Leg) := branch j.parser j.grants x.1.intended x.2

def piece (j : Job) (x : Leg) :=
  let q := x.1.intended
  start q.method q.fields.length ++ ending q.method (code j x)

def stop (j : Job) (xs : List Leg) : Nat :=
  match xs.getLast? with
  | none => 6
  | some x => last x.1.intended.method (code j x)

def Connected (j : Job) (xs : List Leg) :=
  ∀ (i : Nat) x y, xs[i]? = some x → xs[i+1]? = some y →
    code j x = .follow y.1.intended.method

theorem together {t j fmt} (safe : Tape.Safe t j fmt) : Connected j (legs t) := by
  intro i x y h k
  have pair : t.requests[i+1]? = some y.1.intended := by
    have eq : t.requests = (legs t).map (fun z => z.1.intended) := by
      simp [Tape.requests,legs,Function.comp_def]
    rw [eq,List.getElem?_map,k]; rfl
  obtain ⟨f,reply,e,_,_,_,relation⟩ := previous safe pair
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  rw [legs,List.getElem?_append_left lt,e] at h
  cases h
  exact follow.mpr ⟨_,relation,rfl⟩

theorem walk_all {j xs} (chain : Connected j xs) :
    walk graph 6 (xs.flatMap (piece j)) (stop j xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := frame x.1.intended.method x.1.intended.fields.length (code j x)
    cases xs with
    | nil => simpa [stop,piece] using one
    | cons y ys =>
      have first := chain 0 x y rfl rfl
      have back : last x.1.intended.method (code j x) = 6 := by rw [first];rfl
      rw [back] at one
      have tail := ih (fun i a b => chain (i+1) a b)
      simpa [stop,piece] using append one tail

/-- Reconstruct the selected path from a private history. This is
    control-flow evidence. It does not timestamp a worker instruction. -/
def path (j : Job) (t : Tape) : List Nat :=
  let xs := legs t
  if xs.isEmpty then [] else
    0 :: (entry ++ xs.flatMap (piece j) ++
      if xs.length = 6 ∧ stop j xs = 6 then exhausted else [])

def destination (j : Job) (t : Tape) :=
  if (legs t).length = 6 ∧ stop j (legs t) = 6 then 105 else stop j (legs t)

theorem audit {t j fmt} (safe : Tape.Safe t j fmt) :
    (path j t = [] ∧ t.requests = []) ∨
    ∃ tail, path j t = 0 :: tail ∧ walk graph 0 tail (destination j t) := by
  have all := append boundaries.1 (walk_all (together safe))
  unfold path destination
  dsimp only
  split
  · left
    rename_i none
    have empty : legs t = [] := by simpa using none
    have eq : t.requests = (legs t).map (fun z => z.1.intended) := by
      simp [Tape.requests,legs,Function.comp_def]
    exact ⟨rfl,by rw [eq,empty];rfl⟩
  · right
    split
    · rename_i h
      rw [h.2] at all
      exact ⟨_,rfl,append all boundaries.2⟩
    · exact ⟨_,rfl,by rwa [List.append_nil]⟩

end HttpExchange.Listing
