import TypedCore.Statements

namespace TypedCore.Loop
open Functional Pilot

def here (i : Nat) : Locals := ⟨some (word i),none⟩

def headAt (l : Layout) (xs : Array UInt8) (i f : Nat) : Machine :=
  ⟨.live (scan l) [],here i,f,paid xs i⟩

def inside (l : Layout) (xs : Array UInt8) (i f : Nat) : Machine :=
  ⟨.live (iteration l) [(scan l,none)],here i,f,.debit :: paid xs i⟩

def width : Layout → Nat | .normal => 5 | .early => 6

theorem enter (l : Layout) (xs : Array UInt8) (b : Nat) :
    execute (tool l) xs b 1 = headAt l xs 0 b := rfl

theorem debit (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i f : Nat) (hi : i < xs.size) :
    tick xs (headAt l xs i (f+1)) = inside l xs i f := by
  have cmp : (word i).slt (word xs.size) = true := by
    simp [BitVec.slt_iff_toInt_lt,signed_small i (by omega),signed_small _ hx,hi]
  change Machine.mk (if (word i).slt (word xs.size) then _ else _) _ _ _ = _
  rw [if_pos cmp]
  rfl

theorem full_address (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) :
    (word base + word i).toNat = base + i ∧ base + i < 2^32 ∧
    (⟨xs⟩ : Store).owns (base + i) := by
  simp [word,base,BitVec.toNat_add,Store.owns]
  omega

theorem read_byte (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) :
    inputByte.eval xs (here i) (.debit :: paid xs i) =
      some (word xs[i].toNat,paid xs (i+1)) := by
  have addr : (Expr.plus .ptr .index).eval xs (here i) = some (word base + word i) := rfl
  simp [inputByte,Operand.eval,addr,(full_address xs hx i hi).1,Store.read,hi,paid,Nat.not_lt.mpr (Nat.le_add_right base i)]

theorem increment_word (i : Nat) : word i + 1 = word (i+1) := by
  exact (BitVec.ofNat_add i 1).symm

def tested (l : Layout) (xs : Array UInt8) (i f : Nat) (byte : UInt8) : Machine :=
  let hit := word byte.toNat = 10
  let tr := paid xs (i+1)
  match l with
  | .normal =>
    ⟨.live (if hit then .ret (.plus (pack .index) (.lit 1)) else .stop)
      [(.assign increment .stop,none),(scan l,none)],here i,f,tr⟩
  | .early =>
    ⟨.live (if hit then .ret (pack .index) else .stop)
      [(.stop,some (word byte.toNat)),(scan l,none)],
      ⟨some (word (i+1)),some (word byte.toNat)⟩,f,tr⟩

def beforeTest : Layout → Nat | .normal => 2 | .early => 4

theorem test_byte (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i f : Nat) (hi : i < xs.size) :
    walk xs (beforeTest l) (headAt l xs i (f+1)) = tested l xs i f xs[i] := by
  have load := read_byte xs hx i hi
  cases l
  · change walk xs (1+1) _ = _
    rw [walk,debit _ _ hx _ _ hi]
    simp only [walk,inside,tick,iteration,statement,load,Expr.eval]
    rfl
  · change walk xs (3+1) _ = _
    rw [walk,debit _ _ hx _ _ hi]
    have step : tick xs (inside .early xs i f) =
        ⟨.live (.assign increment (.branch (.pure .byte) (.lit 10)
            (.ret (pack .index)) .stop .stop)) [(scan .early,none)],
          ⟨some (word i),some (word xs[i].toNat)⟩,f,paid xs (i+1)⟩ := by
      simp only [inside,tick,statement,iteration,load]
      rfl
    rw [walk,step]
    simp only [tested,← increment_word]
    rfl

theorem advance (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i f : Nat) (hi : i < xs.size) (miss : xs[i] ≠ 10) :
    walk xs (width l) (headAt l xs i (f+1)) = headAt l xs (i+1) f := by
  have ne : word xs[i].toNat ≠ 10 := by
    intro e
    have h := byte_equal xs[i]
    rw [if_neg miss,e] at h
    contradiction
  have len : width l = beforeTest l + (if l = .normal then 3 else 2) := by cases l <;> rfl
  rw [len,compose,test_byte _ _ hx _ _ hi]
  cases l <;> simp only [tested,if_neg ne,headAt,here,← increment_word] <;> rfl

theorem hit (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i f : Nat) (hi : i < xs.size) (lf : xs[i] = 10) :
    ∃ v, walk xs (beforeTest l + 1) (headAt l xs i (f+1)) =
      ⟨.done (packed (i+1)),v,f,.returned (packed (i+1)) :: paid xs (i+1)⟩ := by
  rw [compose,test_byte _ _ hx _ _ hi,lf]
  cases l
  · have inc : packed (i+1) = packed i + 1 := by
      unfold packed
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [inc]
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem eof (l : Layout) (xs : Array UInt8) (f : Nat) :
    walk xs 2 (headAt l xs xs.size (f+1)) =
      ⟨.done (packed xs.size),here xs.size,f,
        .returned (packed xs.size) :: .debit :: paid xs xs.size⟩ := by
  have cmp : (word xs.size).slt (word xs.size) = false := by
    simp [Bool.eq_false_iff,BitVec.slt_iff_toInt_lt]
  have step : tick xs (headAt l xs xs.size (f+1)) =
      ⟨.live (.ret (pack .len)) [],here xs.size,f,.debit :: paid xs xs.size⟩ := by
    change Machine.mk (if (word xs.size).slt (word xs.size) then _ else _) _ _ _ = _
    rw [cmp]
    rfl
  rw [walk,step]
  rfl

theorem unpaid (l : Layout) (xs : Array UInt8) (i : Nat) :
    walk xs 1 (headAt l xs i 0) = ⟨.exhausted,here i,0,paid xs i⟩ := rfl

theorem reach_head (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget i : Nat) (hi : i ≤ firstLF xs) (hf : i ≤ budget) :
    execute (tool l) xs budget (1 + i * width l) = headAt l xs i (budget-i) := by
  induction i with
  | zero => simpa using enter l xs budget
  | succ i ih =>
    have h := ih (by omega) (by omega)
    rw [show budget-i = budget-(i+1)+1 by omega] at h
    have size := firstLF_bound xs
    unfold execute at h ⊢
    rw [Nat.succ_mul, ← Nat.add_assoc, compose, h,
      advance l xs hx i (budget-(i+1)) (by omega) (before_first hi)]

def bound (xs : Array UInt8) := 6 * (xs.size + 1)

def final (xs : Array UInt8) (budget : Nat) (v : Locals) : Machine :=
  if cost xs ≤ budget then
    ⟨.done (packed (resultSize xs)),v,budget - cost xs,finalTrace xs⟩
  else ⟨.exhausted,v,0,paid xs budget⟩

theorem enough (l : Layout) (xs : Array UInt8) (i k clock : Nat)
    (hi : i ≤ xs.size) (hk : k ≤ 5) (hc : bound xs ≤ clock) :
    ∃ extra, clock = 1 + i * width l + k + extra := by
  have hw : i * width l ≤ xs.size * 6 := Nat.mul_le_mul hi (by cases l <;> decide)
  unfold bound at hc
  exact ⟨clock - (1+i*width l+k), by omega⟩

/-- A valid launch always finishes. In particular, running out of credit
    at the false header is an observable refusal before the final return. -/
theorem finishes (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget clock : Nat) (hc : bound xs ≤ clock) :
    ∃ v, execute (tool l) xs budget clock = final xs budget v := by
  have size := firstLF_bound xs
  by_cases paidEnough : cost xs ≤ budget
  · have fuel : firstLF xs + 1 ≤ budget := paidEnough
    have pre := reach_head l xs hx budget (firstLF xs) (by omega) (by omega)
    rw [show budget - firstLF xs = budget - cost xs + 1 by unfold cost; omega] at pre
    unfold execute at pre ⊢
    by_cases present : firstLF xs < xs.size
    · obtain ⟨v,h⟩ := hit l xs hx _ (budget - cost xs) present (found present)
      obtain ⟨extra,time⟩ := enough l xs _ (beforeTest l + 1) clock size
        (by cases l <;> decide) hc
      have len : resultSize xs = firstLF xs + 1 := Nat.min_eq_left present
      refine ⟨v,?_⟩
      rw [time,compose,compose,pre,h,stable xs (by rfl),final,if_pos paidEnough,
        finalTrace,if_pos present,len]
      rfl
    · rw [show firstLF xs = xs.size by omega] at pre
      obtain ⟨extra,time⟩ := enough l xs xs.size 2 clock (by omega) (by omega) hc
      have len : resultSize xs = xs.size := Nat.min_eq_right (by unfold cost; omega)
      refine ⟨here xs.size,?_⟩
      rw [time,compose,compose,pre,eof,stable xs (by rfl),final,if_pos paidEnough,
        finalTrace,if_neg present,len]
  · have low : budget ≤ firstLF xs := by unfold cost at paidEnough; omega
    have pre := reach_head l xs hx budget budget low (by omega)
    rw [Nat.sub_self] at pre
    obtain ⟨extra,time⟩ := enough l xs budget 1 clock (by omega) (by omega) hc
    unfold execute at pre ⊢
    refine ⟨here budget,?_⟩
    rw [time,compose,compose,pre,unpaid,stable xs (by rfl),final,if_neg paidEnough]

end TypedCore.Loop
