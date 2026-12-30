import StreamBudget.Receipt
namespace StreamBudget
open StreamLine

variable {es more : List Event} {b n id cap : Nat} {i : Image} {p : Policy}
  {engine : Engine} {r : Receipt} {xs : Bytes}

theorem any_cut (ok : verify i engine p b es r = true) {pre}
    (part : pre <+: es) : SoundPrefix p pre ∧
      (view pre).received <+: (view es).received ∧
      (view pre).written <+: (view es).written ∧
      ∃ a, verify i engine p b pre a = true ∧ a.log = ledger b pre := by
  obtain ⟨chk,word,_,u,run,_⟩ := accepted.mp ok
  have same : cut b pre = pre := by
    by_cases eq : pre = es
    · exact eq.symm ▸ (accepted.mp ok).2.2.1
    by_cases enough : price es ≤ b
    · exact funded (Nat.le_trans (monotone part) enough)
    · have first : Exhausted b es := (accepted.mp ok).2.2.1 ▸ fails (Nat.lt_of_not_ge enough)
      exact funded (proper first part eq)
  refine ⟨every_cut run part,?_⟩
  obtain ⟨tail,rfl⟩ := part
  obtain ⟨_,first,_⟩ := split_run run
  have keep := retained pre tail
  exact ⟨keep.1,keep.2,_,accepted.mpr ⟨chk,word,same,_,first,rfl⟩,rfl⟩

def paid (cs : List Call) := (cs.map (fun c => c.sample.paid)).sum

theorem paid_exact (b : Nat) (es : List Event) :
    paid (calls b es) = min b (price es) := by
  induction es generalizing b with
  | nil => simp [paid,calls,price]
  | cons e es ih =>
    by_cases c : e = .cancel
    · simp [c,calls,price,paid]
    cases read : getRead e with
    | none => simp [calls,c,read,price,free read,ih]
    | some pair =>
      obtain ⟨k,ys⟩ := pair
      simp only [calls,price,read,if_neg c,paid_read read]
      rw [show ∀ x xs, paid (x::xs) = x.sample.paid + paid xs by simp [paid],ih]
      unfold predict
      split <;> simp only <;> omega

theorem account (ok : verify i engine p b es r = true) :
    paid r.log.calls + r.log.left = b ∧
    paid r.log.calls = min b (price es) ∧
    paid r.log.calls ≤ 2*(through (view (Tight.active es)).received).length + 1 := by
  obtain ⟨_,_,_,_,run,_⟩ := accepted.mp ok
  rw [(exact_receipt ok).1]
  simp only [ledger,paid_exact]
  have bound := (Tight.charging run).2
  exact ⟨by omega,trivial,Nat.le_trans (Nat.min_le_right ..) bound⟩

theorem split_calls (pre : List Event) (no : .cancel ∉ pre) (b : Nat) (tail : List Event) :
    calls b (pre ++ tail) = calls b pre ++ calls (b-debits pre) tail := by
  induction pre generalizing b with
  | nil => simp [calls,debits]
  | cons e es ih =>
    simp only [List.mem_cons,not_or] at no
    have ne := Ne.symm no.1
    have eq : debits (e::es) = debit e + debits es := by simp [debits]
    cases read : getRead e with
    | none => simp [calls,ne,read,ih no.2,eq,free read]
    | some pair =>
      obtain ⟨t,ys⟩ := pair
      simp [calls,ne,read,ih no.2,eq,paid_read read,Nat.sub_sub]

theorem no_charge (pre tail : List Event) (b : Nat) :
    calls b (pre ++ .cancel :: tail) = calls b pre := by
  induction pre generalizing b with
  | nil => simp [calls]
  | cons e es ih =>
    by_cases eq : e = .cancel
    · simp [eq,calls]
    cases read : getRead e with
    | none => simp [eq,calls,read,ih]
    | some pair =>
      obtain ⟨t,ys⟩ := pair
      simp [eq,calls,read,ih]

theorem cancellation {pre}
    (ok : verify i engine p b (pre ++ .cancel :: more) r = true) :
    r.log.calls = calls b pre ∧ r.log.left = b-price pre ∧
    (∀ e ∈ more, Settlement e) ∧
    ∃ s, r.result = .normal s ∧ Cancelling s := by
  obtain ⟨_,_,_,t,run,_⟩ := accepted.mp ok
  obtain ⟨eq,_,how⟩ := exact_receipt ok
  obtain ⟨stop,only⟩ := no_restart run
  have enough : price (pre ++ .cancel :: more) ≤ b := by
    apply Nat.le_of_not_gt
    intro over
    have low := (exact_receipt ok).2.1.mpr over
    have h := (terminal ok low).2.2 pre (List.prefix_append _ _) (by
      intro e; have len := congrArg List.length e; simp at len)
    rw [cancelled] at over
    omega
  rw [eq]
  exact ⟨no_charge ..,by simp [ledger,cancelled],only,_,(how _).mpr ⟨enough,run⟩,stop⟩

/-- No write or reply on behalf of the unpaid invocation. All bytes in
    the read and every preceding write stay visible. The ticket is posted. -/
theorem stop (ok : verify i engine p b es r = true) (low : r.result = .exhausted) :
    ∃ pre k channel capacity chunk,
      es = pre ++ [.commit k (.read channel capacity) chunk] ∧
      Permitted p (view pre) (.read channel capacity) ∧
      (view es).received = (view pre).received ++ chunk ∧
      (view es).written = (view pre).written ∧ cursor es = .posted k ∧
      r.log.calls = calls b pre ++ [⟨k,b-debits pre,chunk,⟨none,b-debits pre,0,b-debits pre+1⟩⟩] := by
  obtain ⟨_,_,_,_,run,_⟩ := accepted.mp ok
  obtain ⟨pre,k,channel,capacity,chunk,rfl,no,_,hi⟩ := (terminal ok low).1
  have auth := ((secure run) pre _ [] rfl).1.1
  refine ⟨pre,k,channel,capacity,chunk,rfl,auth,?_,?_,?_,?_⟩
  · rw [view_snoc];rfl
  · rw [view_snoc];rfl
  · simp [cursor,List.foldl_append,move]
  · rw [(exact_receipt ok).1]
    simp [ledger,split_calls pre no,calls,getRead,predict,
      show ¬demand chunk ≤ b-debits pre by omega]

theorem no_suffix (ok : verify i engine p b es r = true) (low : r.result = .exhausted)
    (extra : more ≠ []) (other : Receipt) :
    verify i engine p b (es ++ more) other = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have over := (exact_receipt ok).2.1.mp low
  have next := Nat.lt_of_lt_of_le over (monotone (List.prefix_append _ more))
  have out := (exact_receipt yes).2.1.mpr next
  have enough := (terminal yes out).2.2 es (List.prefix_append _ _) (by simp [extra])
  omega

end StreamBudget
