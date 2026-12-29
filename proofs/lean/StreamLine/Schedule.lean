import StreamLine.Execution

namespace StreamLine

/-- An unconstrained sequence of short-transfer and delay choices.
    Positive quotas explain progress without forbidding a one-byte transfer.
    A successful read of zero is possible only at the end of this source. -/
structure Choice where
  extra : Nat := 0
  before : Nat := 0
  after : Nat := 0
deriving DecidableEq, Repr

abbrev Schedule := Nat → Choice

def delivered (p : Policy) (q : Choice) (rest : Bytes) : Task → Bytes
  | .read => rest.take (min p.capacity (q.extra + 1))
  | .write buf _ => buf.take (q.extra + 1)
  | _ => []

def remaining (rest : Bytes) (t : Task) (xs : Bytes) :=
  match t with
  | .read => rest.drop xs.length
  | _ => rest

def turn (q : Choice) (n : Nat) (op : Op) (xs : Bytes) : List Event :=
  [.ask n op] ++ List.replicate q.before (.delay n) ++
    [.commit n op xs] ++ List.replicate q.after (.delay n) ++ [.reply n true]

/-- One credit per request. An insufficient allowance leaves a prefix,
    without synthesizing a success, failure, or EOF. -/
def drive (p : Policy) (schedule : Schedule) : Nat → Nat → Bytes → Task → List Event
  | 0,_,_,_ => []
  | fuel+1,n,rest,t =>
    let xs := delivered p (schedule n) rest t
    turn (schedule n) n (request p t) xs ++
    match advance t xs with
    | none => []
    | some u => drive p schedule fuel (n+1) (remaining rest t xs) u

def session (p : Policy) (schedule : Schedule) (fuel : Nat) (source : Bytes) :=
  if Granted p then drive p schedule fuel 0 source .start else []

def rank (rest : Bytes) : Task → Nat
  | .start => 2 * rest.length + 4
  | .read => 2 * rest.length + 3
  | .write buf _ => 2 * rest.length + 3 + buf.length
  | .closeIn => 2
  | .closeOut => 1

def Related (source rest : Bytes) (v : View) :=
  v.received ++ rest = source ∧ (EndRead v → rest = [])

variable {p : Policy} {q : Choice} {n : Nat} {t u : Task} {v : View}
  {source rest xs : Bytes}

theorem delayed {s : State} (h : step p s (.delay n) = some s) (k : Nat) :
    run p s (List.replicate k (.delay n)) = some s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,run,h]; exact ih

theorem waited (n k : Nat) (v : View) :
    (List.replicate k (.delay n)).foldl note v = v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ih

theorem turn_checked (h : legal p t xs = true) (n q) :
    run p (.ready n t) (turn q n (request p t) xs) = some (resume n (advance t xs)) := by
  have w₁ : step p (.pending n t false) (.delay n) = some (.pending n t false) := by simp [step]
  have w₂ : step p (.held n (advance t xs) false) (.delay n) =
      some (.held n (advance t xs) false) := by simp [step]
  simp only [turn,join,run,step,Option.bind_some,
    and_self,if_true, h, delayed w₁, delayed w₂,settle,Bool.false_eq_true,if_false]

theorem turn_view (q n op xs v) :
    (turn q n op xs).foldl note v = record v op xs := by
  simp only [turn,List.foldl_append,List.foldl_cons,List.foldl_nil,waited,note]

theorem supplied (g : Good p v t) (q rest) :
    legal p t (delivered p q rest t) = true := by
  cases t with
  | write buf f =>
    simp only [legal,delivered,Bool.and_eq_true,Bool.not_eq_true',
      List.isPrefixOf_iff_prefix]
    exact ⟨by simp [g.nonempty],List.take_prefix ..⟩
  | read => simp [legal,delivered]; omega
  | _ => rfl

theorem end_iff (a : Granted p) :
    delivered p q rest .read = [] ↔ rest = [] := by
  have := a.2.2.2.1
  simp [delivered,List.take_eq_nil_iff]
  omega

theorem related_step (a : Granted p) (r : Related source rest v) (t : Task) (q : Choice) :
    let bs := delivered p q rest t
    Related source (remaining rest t bs) (record v (request p t) bs) := by
  cases t with
  | read =>
    let bs := delivered p q rest .read
    have part : bs <+: rest := List.take_prefix ..
    refine ⟨?_,?_⟩
    · change (v.received ++ bs) ++ rest.drop bs.length = source
      rw [List.append_assoc,← r.1]
      exact congrArg (v.received ++ ·) (by
        conv => lhs; lhs; rw [List.prefix_iff_eq_take.mp part]
        exact List.take_append_drop ..)
    · rintro ⟨k,_,h⟩
      have z : bs = [] := (Prod.mk.inj (Option.some.inj h)).2
      have empty := (end_iff a).mp z
      simp [remaining,empty]
  | _ => exact r

theorem descends (g : Good p v t)
    (next : advance t (delivered p q rest t) = some u) :
    rank (remaining rest t (delivered p q rest t)) u < rank rest t := by
  cases t with
  | start => cases next; simp [rank,remaining]
  | read =>
    let bs := delivered p q rest .read
    have len : bs.length ≤ rest.length := (List.take_prefix ..).length_le
    have width : (scan bs).length ≤ bs.length := (List.take_prefix ..).length_le
    change advance .read bs = some u at next
    change rank (rest.drop bs.length) u < _
    simp only [advance,List.isEmpty_iff] at next
    split at next
    · cases next; simp [rank]
    next h =>
      have := List.length_pos_iff.mpr h
      cases next
      simp only [rank,List.length_drop]
      omega
  | write buf f =>
    have := List.length_pos_iff.mpr g.nonempty
    simp only [advance,delivered,List.isEmpty_iff] at next
    split at next
    · cases next; cases f <;> simp [rank,remaining] <;> omega
    · cases next; simp [rank,remaining]; omega
  | closeIn => cases next; exact Nat.lt_succ_self 1
  | closeOut => contradiction

end StreamLine
