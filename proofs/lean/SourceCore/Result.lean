import SourceCore.Check

namespace SourceCore
open Functional.Wasm hiding Bytes Request header

/-- Reference result under the one-page ABI. No external call is made. -/
def Agrees (s : Subject) (xs : Array UInt8) (b : Nat) (bytes : Array UInt8) (charge : Nat) : Prop :=
  ∃ v, (expected s xs b).pc = .halt (.returned v) ∧
    unpackResult xs v = some bytes ∧ (expected s xs b).fuel + charge = b

/-- At and after the source bound, there is a return with the specified
    byte sequence and charge. Even before that bound all observed reads
    and debits must have been authorized by the initial guest resources. -/
def Result (s : Subject) (raw : Bytes)
    (xs : Array UInt8) (b : Nat) (bytes : Array UInt8) (charge : Nat) : Prop :=
  ∀ n, ∃ m, runText raw xs b n = some m ∧
    m.control ≠ .fault ∧ Functional.recorded ⟨xs⟩ m.trace ∧
    m.fuel + Functional.debits m.trace = b ∧
    (TypedCore.Loop.ticks s xs ≤ n → ∃ v, m.control = .done v ∧
      unpackResult xs v = some bytes ∧ m.fuel + charge = b ∧
      Functional.debits m.trace = charge)

theorem returned {m : TypedCore.Loop.Machine} {out : Config} {v}
    (stop : TypedCore.Loop.outcome m = some out) (pc : out.pc = .halt (.returned v)) :
    m.control = .done v ∧ m.fuel = out.fuel := by
  obtain ⟨ctrl,locals,fuel,tr⟩ := m
  cases ctrl <;> simp [TypedCore.Loop.outcome] at stop
  · subst out; simpa using pc
  · subst out; simp at pc

theorem result {s r} (src : Checked s r)
    {xs : Array UInt8} {b : Nat} {bytes : Array UInt8} {charge : Nat}
    (fits : xs.size ≤ 4096) (answer : Agrees s xs b bytes charge) : Result s r.text xs b bytes charge := by
  intro n
  have safe := (src.lower.typed xs fits b).1 n
  refine ⟨_,src.steps _ _ _,safe.1,safe.2.1,safe.2.2,?_⟩
  intro hn
  obtain ⟨v,pc,out,paid⟩ := answer
  have stop := src.finishes xs fits b n hn
  rw [src.steps] at stop
  have ret := returned (m := TypedCore.Loop.execute (TypedCore.Loop.program s)
    xs b n) stop pc
  rw [← ret.2] at paid
  exact ⟨v,ret.1,out,paid,Nat.add_left_cancel (safe.2.2.trans paid.symm)⟩

theorem agrees_iff {s r} (src : Checked s r)
    (xs : Array UInt8) (b : Nat) (bytes : Array UInt8) (charge : Nat)
    (fits : xs.size ≤ 4096) :
    Result s r.text xs b bytes charge ↔ Agrees s xs b bytes charge := by
  refine ⟨?_,result src fits⟩
  intro verified
  let n := TypedCore.Loop.ticks s xs
  obtain ⟨m,ran,_,_,_,done⟩ := verified n
  obtain ⟨v,pc,out,paid,_⟩ := done (Nat.le_refl _)
  have h := src.finishes xs fits b n (Nat.le_refl _)
  rw [ran] at h
  change TypedCore.Loop.outcome m = some _ at h
  rw [TypedCore.Loop.outcome,pc] at h
  rw [Agrees,← Option.some.inj h]
  exact ⟨v,rfl,out,paid⟩

/-- No success premise. For the guest, the exact cost is sufficient
    and necessary. A smaller budget cannot produce this result. -/
theorem exact_result {s r} (src : Checked s r)
    (xs : Array UInt8) (b : Nat) (bytes : Array UInt8) (charge : Nat)
    (fits : xs.size ≤ 4096) :
    Result s r.text xs b bytes charge ↔
      need s xs ≤ b ∧
      bytes = outputBytes s xs ∧ charge = need s xs := by
  rw [agrees_iff src xs b bytes charge fits]
  cases s with
  | echo =>
    simp [Agrees,expected,need,outputBytes,
      unpack_exact xs fits _ (Nat.le_refl _),eq_comm]
  | line l =>
    have size : Functional.Pilot.resultSize xs ≤ xs.size := Nat.min_le_right _ _
    by_cases enough : Functional.Pilot.cost xs ≤ b
    · simp [Agrees,expected,answer,enough,need,outputBytes,Functional.Pilot.firstLine,
        unpack_exact xs fits _ size]
      constructor
      · rintro ⟨h,q⟩; exact ⟨h.symm,by omega⟩
      · rintro ⟨h,q⟩; exact ⟨h.symm,by omega⟩
    · simp [Agrees,expected,answer,enough,need]

/-- An underfunded run ends at the first unpaid loop header, with zero
    credit and exactly the prefix of events that was paid for. -/
theorem exhausted {s r} (src : Checked s r) (xs : Array UInt8) (fits : xs.size ≤ 4096)
    (b : Nat) (short : b < need s xs) (n : Nat) (hn : TypedCore.Loop.ticks s xs ≤ n) :
    (runText r.text xs b n >>= TypedCore.Loop.outcome) =
      some ⟨.halt .exhausted,0,Functional.Pilot.paid xs b⟩ := by
  rw [src.finishes xs fits b n hn]
  cases s with
  | echo => simp [need] at short
  | line l =>
    simp only [need] at short
    rw [expected,answer,if_neg (Nat.not_le.mpr short)]

end SourceCore
