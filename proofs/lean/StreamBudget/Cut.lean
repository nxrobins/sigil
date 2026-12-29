import StreamBudget.Chunk
namespace StreamBudget

open StreamLine

/-- Only read commitments before cancellation start new guest invocations. -/
def price : List Event → Nat
  | [] => 0
  | e :: es => if e = .cancel then 0 else debit e + price es

/-- The unfunded read, if any, has already committed. Its reply and any
    later events are outside the observed history. -/
def cut (b : Nat) : List Event → List Event
  | [] => []
  | e :: es =>
    if e = .cancel then e::es
    else if debit e ≤ b then e :: cut (b-debit e) es else [e]

def shortage (b : Nat) (es : List Event) := decide (b < price es)

variable {es pre more : List Event} {b : Nat}

theorem cancelled (pre more) :
    price (pre ++ .cancel :: more) = price pre := by
  induction pre with
  | nil => simp [price]
  | cons e es ih => simp only [List.cons_append,price,ih]

theorem clean (h : Event.cancel ∉ es) (more) :
    price (es ++ more) = debits es + price more := by
  induction es with
  | nil => simp [debits]
  | cons e es ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.cons_append,price,if_neg (Ne.symm h.1),ih h.2]
    simp [debits,Nat.add_assoc]

theorem upper (es) : price es ≤ debits es := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    rw [price];split
    · exact Nat.zero_le _
    · exact Nat.add_le_add_left ih _

theorem monotone (part : pre <+: es) : price pre ≤ price es := by
  obtain ⟨tail,rfl⟩ := part
  induction pre with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    simp only [List.cons_append,price]
    split
    · exact Nat.le_refl 0
    · exact Nat.add_le_add_left ih _

theorem initial (b es) : cut b es <+: es := by
  induction es generalizing b with
  | nil => exact List.prefix_rfl
  | cons e es ih =>
    rw [cut];split
    · exact List.prefix_rfl
    · split
      · exact List.cons_prefix_cons.mpr ⟨rfl,ih _⟩
      · simp

theorem funded (h : price es ≤ b) : cut b es = es := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    rw [cut];split
    · rfl
    next ne =>
      rw [price,if_neg ne] at h
      rw [if_pos (by omega),ih (by omega)]

/-- Characterize the exact first unfunded commitment. The prefix is free
    of cancellation and paid from the single original account. -/
def Exhausted (b : Nat) (es : List Event) : Prop :=
  ∃ pre n id cap xs, es = pre ++ [.commit n (.read id cap) xs] ∧
    .cancel ∉ pre ∧ debits pre ≤ b ∧ b < debits pre + demand xs

theorem fails (h : b < price es) : Exhausted b (cut b es) := by
  induction es generalizing b with
  | nil => simp [price] at h
  | cons e es ih =>
    rw [price] at h
    split at h
    · omega
    next ne =>
      rw [cut,if_neg ne]
      split
      next ok =>
        obtain ⟨pre,n,id,cap,xs,eq,no,lo,hi⟩ := ih (b:=b-debit e) (by omega)
        refine ⟨e::pre,n,id,cap,xs,by rw [eq];rfl,by simp [Ne.symm ne,no],?_⟩
        rw [show debits (e::pre) = debit e + debits pre by simp [debits]]
        omega
      next bad =>
        have pos : 0 < debit e := by omega
        have read : ∃ n id cap xs, e = .commit n (.read id cap) xs := by
          cases e with
          | commit n op xs =>
            cases op <;> first | exact ⟨_,_,_,_,rfl⟩ | simp [debit] at pos
          | _ => simp [debit] at pos
        obtain ⟨n,id,cap,xs,rfl⟩ := read
        exact ⟨[],n,id,cap,xs,rfl,by simp,Nat.zero_le _,by simpa [debits,debit,demand] using Nat.lt_of_not_ge bad⟩

theorem over {es} (h : Exhausted b es) : b < price es := by
  obtain ⟨a,n,id,cap,xs,rfl,no,_,hi⟩ := h
  rw [clean no]
  simpa [price,debit,demand] using hi

theorem cutoff (b es) :
    shortage b (cut b es) = true ↔ b < price es := by
  simp only [shortage,decide_eq_true_eq]
  exact ⟨fun h => Nat.lt_of_lt_of_le h (monotone (initial b es)),fun h => over (fails h)⟩

theorem settled (h : Exhausted b es) : cut b es = es := by
  obtain ⟨a,n,id,cap,xs,rfl,no,lo,hi⟩ := h
  induction a generalizing b with
  | nil => simp [cut]
  | cons e a ih =>
    rw [show debits (e::a) = debit e + debits a by simp [debits]] at lo hi
    simp only [List.mem_cons,not_or] at no
    rw [List.cons_append,cut,if_neg (Ne.symm no.1),if_pos (by omega),
      ih (b:=b-debit e) no.2 (by omega) (by omega)]

theorem idempotent (b es) : cut b (cut b es) = cut b es := by
  by_cases low : b < price es
  · exact settled (fails low)
  · rw [funded (Nat.le_of_not_gt low),funded (Nat.le_of_not_gt low)]

theorem proper {a : List Event} (stop : Exhausted b es) (part : a <+: es) (ne : a ≠ es) :
    price a ≤ b := by
  obtain ⟨pre,n,id,cap,xs,rfl,no,lo,_⟩ := stop
  have pref : a <+: pre := by
    have len : a.length ≤ pre.length := by
      have lt := Nat.lt_of_le_of_ne part.length_le (mt part.eq_of_length ne)
      simp at lt;omega
    have eq := List.prefix_iff_eq_take.mp part
    rw [List.take_append_of_le_length len] at eq
    exact List.prefix_iff_eq_take.mpr eq
  exact Nat.le_trans (monotone pref) (Nat.le_trans (upper pre) lo)

end StreamBudget
