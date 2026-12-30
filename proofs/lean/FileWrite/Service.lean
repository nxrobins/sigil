import FileWrite.Invariant

namespace FileWrite

/-- A finite sequence of deviations from full service. A quota k permits
    k+1 bytes, capped at the offer. No more deviations means the provider
    accepts the entire next offer. A stalled call has only a prefix. -/
inductive Turn where
  | interrupted | quota (k : Nat) | zero | failed
  deriving DecidableEq, Repr

structure Answer where
  events : List Event
  status : Status
  deriving DecidableEq, Repr

def finish (o : Object) (k : Status) : Answer := ⟨[.drop o, .reply k.code], k⟩

def prepend (o : Object) (xs : Bytes) (result : Event) (tail : Answer) : Answer :=
  ⟨.offer o xs :: result :: tail.events, tail.status⟩

def serve (o : Object) (xs : Bytes) : List Turn → Answer
  | [] =>
    if xs = [] then finish o .ok
    else prepend o xs (.commit o xs) (finish o .ok)
  | t :: ts =>
    if xs = [] then finish o .ok
    else match t with
    | .interrupted => prepend o xs .interrupted (serve o xs ts)
    | .quota k =>
      let part := xs.take (k+1)
      prepend o xs (.commit o part) (serve o (xs.drop part.length) ts)
    | .zero => prepend o xs .zero (finish o .zero)
    | .failed => prepend o xs .failed (finish o .writeIO)

def Checks (o : Object) (xs : Bytes) (a : Answer) : Prop :=
  run o (next xs) a.events = some (.stopped a.status)

theorem empty (o) : Checks o [] (finish o .ok) := by
  simp [Checks,finish,run,next,step]

theorem progress {o xs ys a} (ne : ys ≠ []) (hp : ys <+: xs)
    (ok : Checks o (xs.drop ys.length) a) : Checks o xs (prepend o xs (.commit o ys) a) := by
  have nx : xs ≠ [] := fun h => ne (by simpa [h] using hp)
  simpa [Checks,prepend,next,nx,run,step,ne,hp] using ok

theorem conforms (o xs ts) : Checks o xs (serve o xs ts) := by
  induction ts generalizing xs with
  | nil =>
    rw [serve.eq_def]
    dsimp only
    split
    · subst xs; exact empty _
    · rename_i ne
      exact progress ne (List.prefix_refl _) (by simpa using empty o)
  | cons t ts ih =>
    rw [serve.eq_def]
    dsimp only
    split
    · subst xs; exact empty _
    · rename_i ne
      cases t with
      | interrupted => simpa [Checks,prepend,next,ne,run,step] using ih xs
      | quota k =>
        have live : xs.take (k+1) ≠ [] := by cases xs <;> simp_all
        exact progress live (List.take_prefix ..) (ih _)
      | zero | failed => simp [Checks,prepend,finish,next,ne,run,step]

def Progressing (ts : List Turn) : Prop := ∀ t ∈ ts, t ≠ .zero ∧ t ≠ .failed

theorem completes {ts} (h : Progressing ts) (o xs) : (serve o xs ts).status = .ok := by
  induction ts generalizing xs with
  | nil => simp [serve,prepend,finish]; split <;> rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have ok : Progressing ts := fun x hx => h x (by simp [hx])
    rw [serve.eq_def]
    dsimp only
    split
    · rfl
    · cases t <;> simp_all [prepend]

theorem required {ts} (h : Progressing ts) (o xs) :
    run o (next xs) (serve o xs ts).events = some (.stopped .ok) ∧
    writes (serve o xs ts).events = xs := by
  have checked := conforms o xs ts
  unfold Checks at checked
  rw [completes h] at checked
  exact ⟨checked,success checked⟩

theorem bounded (o xs ts) : (serve o xs ts).events.length ≤ 2 * ts.length + 4 := by
  induction ts generalizing xs with
  | nil => rw [serve.eq_def]; dsimp only; split <;> simp [prepend,finish]
  | cons t ts ih =>
    rw [serve.eq_def]
    dsimp only
    split
    · simp [finish]
    · cases t <;> simp [finish,prepend]
      · have := ih xs; omega
      · rename_i k
        have := ih (xs.drop (min (k+1) xs.length)); omega
      all_goals omega

end FileWrite
