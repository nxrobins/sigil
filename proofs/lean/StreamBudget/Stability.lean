import StreamBudget.Binding
namespace StreamBudget.Stability
open StreamLine StreamBudget
variable {i j : Image} {e f : Engine} {p q : Policy} {b n : Nat}
  {es js : List Event} {r s : Record}
theorem bytes {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (by simpa using congrArg List.toArray h)
theorem exact (ok : checked i = true) : i = reference i.layout := by
  obtain ⟨a,m,z,_,x,_⟩ := Functional.Wasm.checked ok
  obtain ⟨air,equal,_,metered⟩ := Functional.Lowering.validated a
  have decoded := (Functional.decoder_sound air).2
  have a0 : i.a0 = (Functional.encode (Functional.Pilot.lineCode i.layout)).toByteArray := by
    apply bytes
    simpa [Functional.Wasm.source] using decoded.symm
  have a2 : i.a2 = (Functional.Lowering.imageBytes (Functional.Lowering.lower
      (Functional.Pilot.lineCode i.layout))).toByteArray := by
    apply bytes
    simpa [Functional.Wasm.source] using metered
  have entry : i.entry = Functional.Wasm.entry.toByteArray := by apply bytes; simpa using m
  have inner : i.inner = (Functional.Wasm.binary (Functional.Wasm.body (.line i.layout))).toByteArray :=
    by apply bytes;simpa using x.symm
  have outer : i.outer = ByteArray.empty := by
    apply bytes
    have h : i.outer.data.size = 0 := z
    have len : i.outer.data.toList.length = 0 := by simpa using h
    exact List.eq_nil_of_length_eq_zero len
  have a1 := equal.trans a0
  cases i
  simp only [reference] at *
  congr

theorem identity (ok : check i e p b es r = true) (same : check j f q n js r = true) :
    i = j ∧ e = f ∧ p = q ∧ b = n ∧ es = js := by
  obtain ⟨left,first⟩ := bound.mp ok
  obtain ⟨right,second⟩ := bound.mp same
  have sel := left.symm.trans right
  simp only [StreamBudget.bind,Context.mk.injEq] at sel
  have hi := exact (accepted.mp first).1
  have hj := exact (accepted.mp second).1
  exact ⟨hi.trans ((congrArg reference sel.1).trans hj.symm),sel.2.1,sel.2.2.1,sel.2.2.2,
    (of_decide_eq_true first).2.symm.trans (of_decide_eq_true second).2⟩

theorem lower (le : b ≤ n) (es : List Event) :
    cut b (cut n es) = cut b es ∧ cut b es <+: cut n es := by
  induction es generalizing b n with
  | nil => simp [cut]
  | cons e es ih =>
    by_cases cancelled : e = .cancel
    · simp [cancelled,cut]
    by_cases enough : debit e ≤ b
    · have both := ih (Nat.sub_le_sub_right le (debit e))
      simp only [cut,if_neg cancelled,if_pos (Nat.le_trans enough le),if_pos enough,both.1]
      exact ⟨trivial,List.cons_prefix_cons.mpr ⟨rfl,both.2⟩⟩
    · by_cases top : debit e ≤ n
      · simp [cut,cancelled,enough,top]
      · simp [cut,cancelled,enough,top]

theorem schedule (le : b ≤ n) {a z : Receipt} (h : inspect i e p b es = some a)
    (k : inspect j f p n es = some z) :
    a.log.events <+: z.log.events ∧
    (view a.log.events).received <+: (view z.log.events).received ∧
    (view a.log.events).written <+: (view z.log.events).written ∧
    paid a.log.calls ≤ paid z.log.calls ∧
    (a.result ≠ .exhausted → z.result = a.result ∧ z.log.events = a.log.events) := by
  obtain ⟨he,_,ha⟩ := names_prefix h
  obtain ⟨ke,_,hk⟩ := names_prefix k
  have part : a.log.events <+: z.log.events := he ▸ ke ▸ (lower le es).2
  have now := any_cut hk part
  refine ⟨part,now.2.1,now.2.2.1,?_,?_⟩
  · rw [(account ha).2.1,(account hk).2.1]
    have d := monotone part
    omega
  · intro notEx
    have good : price a.log.events ≤ b :=
      Nat.le_of_not_gt (mt (exact_receipt ha).2.1.mpr notEx)
    have full : price es ≤ b := by
      by_cases lo : b < price es
      · have short := over (fails lo)
        rw [←he] at short
        omega
      · omega
    rw [funded full] at he
    rw [funded (Nat.le_trans full le)] at ke
    obtain ⟨_,_,_,t,run,_⟩ := accepted.mp ha
    rw [he] at run
    have ok1 := ((exact_receipt ha).2.2 t).mpr ⟨good,by rw [he];exact run⟩
    have ok2 := ((exact_receipt hk).2.2 t).mpr (by rw [ke];exact ⟨Nat.le_trans full le,run⟩)
    exact ⟨ok2.trans ok1.symm,ke.trans he.symm⟩
end StreamBudget.Stability
