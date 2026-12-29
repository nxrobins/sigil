import BufferTyped.Blocks

namespace BufferTyped
open BufferCore

inductive Outcome where
  | active
  | done (v : Word)
  | denied
  | fault
  | noSpace
deriving DecidableEq, Repr

def view (u : Machine) : Outcome × World :=
  (match u.status with
    | .live _ => .active
    | .done v => .done v
    | .denied => .denied
    | .fault => .fault
    | .noSpace => .noSpace, u.world)

def observe (s : State) : Outcome × World :=
  (match s.phase with
    | .live _ => .active
    | .done v => .done v
    | .refused => .denied
    | .invalid => .fault
    | .noSpace => .noSpace, s.world)

theorem aligned_view {l u s} (h : Aligned l u s) : view u = observe s := by
  cases h <;> rfl

theorem paired_view {b u s} (h : Paired b u s) : view u = observe s := by
  cases h <;> rfl

def cut (a : List Action) (n : Nat) := ((a.take n).map (·.silent + 1)).sum

def boundary (s : Status) (n : Nat) : Nat :=
  match s with
  | .live c => cut (pending c).1 n
  | _ => 0

/-- Every typed action ends at a real AIR instruction boundary. -/
theorem forward {l e z a b ops u s}
    (h : verify l e z a b ops = true) (rel : Paired b u s) (n : Nat) :
    cut a n ≤ ops.length ∧ view ((a.take n).foldl perform u) =
      observe ((ops.take (cut a n)).foldl exec s) := by
  induction a generalizing b ops u s n with
  | nil => simp [cut,paired_view rel]
  | cons first rest ih =>
    cases n with
    | zero => simp [cut,paired_view rel]
    | succ n =>
      cases sc : matchAction b first ops <;> simp only [verify,sc] at h
      · contradiction
      have ct : first.silent < ops.length := by
        by_cases k : ops.length ≤ first.silent
        · simp [matchAction,List.getElem?_eq_none k] at sc
        · omega
      obtain ⟨bound,eq⟩ := ih h (action_sound rel sc) n
      rw [List.length_drop] at bound
      rw [show cut (first::rest) (n+1) = first.silent + 1 + cut rest n by simp [cut]]
      refine ⟨by omega,?_⟩
      rw [List.take_add (l := ops),List.foldl_append]
      exact eq

theorem silent_prefix {b u s τ ops} (rel : Paired b u s)
    (ok : List.foldlM scalar (symbols b) ops = some τ) (i : Nat) :
    view u = observe ((ops.take i).foldl exec s) := by
  cases rel with
  | fault => rw [after_failure (.inl rfl)]; rfl
  | space => rw [after_failure (.inr rfl)]; rfl
  | @live v r c k w live =>
    rw [← List.take_append_drop i ops, List.foldlM_append] at ok
    cases part : (ops.take i).foldlM scalar (symbols b) with
    | none => simp [part] at ok
    | some σ =>
      obtain ⟨r',eq,_⟩ := scalars_sound (seeded live) part w k
      rw [eq]
      rfl

/-- Conversely the extra scalar operations inside expressions make
    no observations, even when followed by a failed heap operation. -/
theorem backward {l e z a b ops u s}
    (h : verify l e z a b ops = true) (rel : Paired b u s) (i : Nat) :
    ∃ n ≤ a.length, view ((a.take n).foldl perform u) =
      observe ((ops.take i).foldl exec s) := by
  induction a generalizing b ops u s i with
  | nil =>
    cases sc : ops.foldlM scalar (symbols b) <;> simp [verify,sc] at h
    exact ⟨0,Nat.zero_le _,silent_prefix rel sc i⟩
  | cons first rest ih =>
    cases sc : matchAction b first ops <;> simp only [verify,sc] at h
    · contradiction
    by_cases early : i ≤ first.silent
    · cases prefixOk : (ops.take first.silent).foldlM scalar (symbols b) with
      | none => simp [matchAction,prefixOk] at sc
      | some τ =>
        have same := silent_prefix rel prefixOk i
        rw [List.take_take,Nat.min_eq_left early] at same
        exact ⟨0,Nat.zero_le _,same⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show first.silent+1 ≤ i by omega)
      obtain ⟨n,bound,eq⟩ := ih h (action_sound rel sc) j
      refine ⟨n+1,Nat.succ_le_succ bound,?_⟩
      rw [List.take_add (l := ops),List.foldl_append]
      exact eq

theorem before_control {p q l u s} (ok : validates p q l = true) (rel : Aligned l u s)
    (n : Nat) (m : Bool) :
    view (partialTick u n) =
      observe (partialBlock (if m then q.meter else q) s (boundary u.status n)) := by
  cases rel with
  | @live t j v r w get live =>
    obtain ⟨block,read,cert⟩ := linked ok get
    unfold link at cert
    cases pos : pending t.cursor with
    | mk a e =>
      rw [pos] at cert
      obtain ⟨limit,eq⟩ := forward cert (.live t.cursor j w live) n
      simp only [partialTick,pos,partialBlock,boundary]
      cases m with
      | false => simp only [Bool.false_eq_true,if_false,read]; exact eq
      | true =>
        simp only [if_true,Program.meter,List.getElem?_map,read,Option.map,Block.meter]
        cases block.exit <;> simp only [List.take_append_of_le_length limit] <;> exact eq
  | _ => rfl

theorem raw_prefix {p q l u s} (ok : validates p q l = true) (rel : Aligned l u s)
    (i : Nat) : ∃ n, view (partialTick u n) = observe (partialBlock q s i) := by
  cases rel with
  | @live t j v r w get live =>
    obtain ⟨block,read,cert⟩ := linked ok get
    unfold link at cert
    cases pos : pending t.cursor with
    | mk a e =>
      rw [pos] at cert
      obtain ⟨n,_,eq⟩ := backward cert (.live t.cursor j w live) i
      exact ⟨n,by simpa only [partialTick,pos,partialBlock,read] using eq⟩
  | _ => exact ⟨0,rfl⟩

/-- The extra metering instruction on a loop is observed at the
    corresponding typed control step. The terminator can only change
    the private program counter once a valid loop test is available. -/
theorem after_debit (s : State) (x y z : Nat)
    (valid : (finish s (.loop x y z)).phase ≠ .invalid) :
    observe (finish s (.loop x y z)) = observe s := by
  rcases s with ⟨phase,r,w⟩
  cases phase with
  | live k =>
    cases find : r x with
    | none => simp [finish,find,invalid] at valid
    | some v => simp [finish,find,observe]
  | _ => rfl

theorem metered_prefix (q : Program) (s : State) (i : Nat)
    (valid : (step q true s).phase ≠ .invalid) :
    observe (partialBlock q.meter s i) = observe (partialBlock q s i) ∨
    observe (partialBlock q.meter s i) = observe (step q true s) := by
  unfold partialBlock
  cases h : s.phase with
  | live k =>
    simp only [Program.meter,List.getElem?_map]
    cases found : q.blocks[k]? with
    | none => exact .inl rfl
    | some b =>
      rcases b with ⟨ops,exit⟩
      cases exit with
      | loop x y z =>
        by_cases early : i ≤ ops.length
        · left
          simp only [Option.map,Block.meter,List.take_append_of_le_length early]
        · right
          have allOps : (ops ++ [Op.pay]).length ≤ i := by simp; omega
          simp only [step,h,found,block,Option.map,Block.meter,List.take_of_length_le allOps,
            List.foldl_append,List.foldl_cons,List.foldl_nil] at valid ⊢
          exact (after_debit _ x y z valid).symm
      | _ => exact .inl rfl
  | _ => exact .inl rfl

theorem every_prefix {p q l u s} (ok : validates p q l = true) (rel : Aligned l u s)
    (valid : (step q true s).phase ≠ .invalid) (i : Nat) (m : Bool) :
    let t := observe (partialBlock (if m then q.meter else q) s i)
    (∃ n, view (partialTick u n) = t) ∨ view (tick u) = t := by
  intro t
  have pre := raw_prefix ok rel i
  unfold t
  cases m with
  | false => exact .inl pre
  | true =>
    simp only [if_true]
    rcases metered_prefix q s i valid with before|after
    · rw [before]; exact .inl pre
    · rw [after]; exact .inr (aligned_view (block_sound ok rel))

end BufferTyped
