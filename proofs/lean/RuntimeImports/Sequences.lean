import RuntimeImports.Actions

namespace RuntimeImports

/-- At a trap the suffix has not executed. Requests following a trap are
    excluded from the evidence even if the caller knew them in advance. -/
def run (l : Nat) (s : State) : List Request → List Event
  | [] => []
  | q :: qs =>
    let e := step l s q
    e :: if e.ok then run l (e.next s) qs else []

def spent : List Event → Nat
  | [] => 0
  | e::es => e.cost + spent es

def post (s : State) : List Event → State
  | [] => s
  | e::es => post (e.next s) es

def Safe (l : Nat) (s : State) (es : List Event) :=
  let t := post s es
  t.valid l ∧ t.fuel + spent es = s.fuel ∧
    s.heap.bump ≤ t.heap.bump ∧ s.heap.size ≤ t.heap.size

variable {l : Nat} {s : State} {qs : List Request} {es : List Event}

theorem empty (v : s.valid l) : Safe l s [] :=
  ⟨v,rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem prepend {q} (ok : Safe l (after l s q) es) : Safe l s (step l s q :: es) := by
  have ⟨paid,bump,size⟩ := progress l s q
  change (post (after l s q) es).valid l ∧
    (post (after l s q) es).fuel + ((step l s q).cost + spent es) = s.fuel ∧
    s.heap.bump ≤ (post (after l s q) es).heap.bump ∧
    s.heap.size ≤ (post (after l s q) es).heap.size
  exact ⟨ok.1,by have := ok.2.1;omega,Nat.le_trans bump ok.2.2.1,Nat.le_trans size ok.2.2.2⟩

theorem prefixes (v : s.valid l) (pre : es <+: run l s qs) : Safe l s es := by
  induction qs generalizing s es with
  | nil => simp [run] at pre; subst es;exact empty v
  | cons q qs ih =>
    cases es with
    | nil => exact empty v
    | cons e es =>
      simp only [run,List.cons_prefix_cons] at pre
      obtain ⟨rfl,pre⟩ := pre
      apply prepend
      split at pre
      · exact ih (preserved v q) pre
      · simp at pre; subst es; exact empty (preserved v q)

theorem abort {e} (seen : es ++ [e] <+: run l s qs) (err : e.ok = false) :
    run l s qs = es ++ [e] := by
  induction es generalizing s qs with
  | nil =>
    cases qs with
    | nil => simp [run] at seen
    | cons q qs =>
      simp [run] at seen
      simp [run,← seen,err]
  | cons x es ih =>
    cases qs with
    | nil => simp [run] at seen
    | cons q qs =>
      simp only [run,List.cons_append,List.cons_prefix_cons] at seen
      obtain ⟨rfl,pre⟩ := seen
      simp only [run,List.cons_append,List.cons.injEq,true_and]
      split at pre
      next h => rw [if_pos h];exact ih pre
      · simp at pre

theorem unchanged {q rest} (bad : (step l s q).ok = false) :
    run l s (q::rest) = [step l s q] ∧
    (post s (run l s (q::rest))).fuel = s.fuel ∧
    (post s (run l s (q::rest))).heap.bump = s.heap.bump := by
  simp only [run,bad,Bool.false_eq_true,if_false,post]
  exact ⟨trivial,refused bad⟩

/-- A successful prefix can be followed by another invocation on its
    resulting heap and balance. The budget is never reset by this rule. -/
theorem append {rest} (ok : (run l s qs).all Event.ok = true) :
    run l s (qs ++ rest) = run l s qs ++ run l (post s (run l s qs)) rest := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [run,List.all_cons,Bool.and_eq_true] at ok
    rw [if_pos ok.1] at ok
    simp only [List.cons_append,run,ok.1,if_true,post]
    rw [ih ok.2]

theorem no_overlap {a n} (v : s.valid l)
    (yes : (step l s (.alloc n a)).ok = true) (rest : List Request) :
    let first := after l s (.alloc n a)
    let last := post first (run l first rest)
    first.heap.bump = s.heap.bump + n.toInt.toNat ∧ first.heap.bump ≤ last.heap.bump ∧
    first.heap.bump ≤ last.heap.size := by
  have ⟨_,_,_,_,eq,room⟩ := allocated (h:=s.heap) (limit:=l) (a:=a) (n:=n) yes
  have h := prefixes (preserved v (.alloc n a)) (List.prefix_refl (run l _ rest))
  exact ⟨eq,h.2.2.1,Nat.le_trans room h.2.2.2⟩

end RuntimeImports
