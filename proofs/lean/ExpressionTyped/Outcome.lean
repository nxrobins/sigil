import ExpressionTyped.Clock

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open ExpressionCompiler (terminal_choice denied_heap no_fault replayHeap recover_heap)
open BufferCore (reduced strip spent Coupled)

abbrev steps (g : Guest) (xs : Array UInt8) := duration g xs (fee g xs)
abbrev settled (g : Guest) (xs : Array UInt8) := trace g xs (fee g xs) (cap g xs)

def balance (w : World) (extra : Nat) := {w with fuel := extra}

theorem settled_at (g) {xs : Array UInt8} (h : xs.size ≤ bound) {b k}
    (credit : fee g xs ≤ b) (time : steps g xs ≤ k) :
    trace g xs b k =
      {settled g xs with world := balance (settled g xs).world (b-fee g xs)} := by
  obtain ⟨_,eq,remaining,_⟩ := (instanceAt g h).funded b credit 0
  rw [terminal g h b (by rw [funded_time g h credit];exact time)]
  unfold settled
  rw [eq]
  simp [balance,reduced,←remaining]

theorem funded_result (g) {xs : Array UInt8} (h : xs.size ≤ bound) {b k}
    (credit : fee g xs ≤ b) (time : steps g xs ≤ k) :
    readBack (trace g xs b k) = some (spec g xs) := by
  rw [terminal g h b (by rw [funded_time g h credit];exact time)]
  exact ((instanceAt g h).funded b credit 0).2.2.2

theorem done_cost (g) {xs : Array UInt8} (h : xs.size ≤ bound) {b k n}
    (done : (trace g xs b k).phase = .done n) :
    fee g xs ≤ b ∧ steps g xs ≤ k := by
  have endAt : Ended (trace g xs b k) := by simp [Ended,done]
  have ok := (terminal_choice (instanceAt g h) b k endAt).resolve_right
    (fun no => by rw [done] at no;cases no.2)
  have time := (limit g h b k).mp endAt
  rw [funded_time g h ok.1] at time
  exact ⟨ok.1,time⟩

theorem delivers (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k ys) :
    readBack (trace g xs b k) = some ys ↔
      fee g xs ≤ b ∧ steps g xs ≤ k ∧ ys = spec g xs := by
  constructor
  · intro out
    obtain ⟨credit,result⟩ := ((instanceAt g h).visible b ys).mp ⟨k,out⟩
    have time := (limit g h b k).mp (stops out)
    rw [funded_time g h credit] at time
    exact ⟨credit,time,result⟩
  rintro ⟨credit,time,rfl⟩
  exact funded_result g h credit time

theorem connected (g : Guest) : Bridge g (layout g) := bridge (graph g)

theorem lexical (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k n out) :
    Direct.checkedAt g xs b k n out ↔
      fee g xs ≤ b ∧ steps g xs ≤ k ∧ (settled g xs).phase = .done n ∧
      balance (settled g xs).world (b-fee g xs) = out := by
  rw [Direct.checked_iff,Direct.direct_air (connected g)]
  constructor
  · intro ok
    obtain ⟨credit,time⟩ := done_cost g h ok.1
    rw [settled_at g h credit time] at ok
    exact ⟨credit,time,ok⟩
  rintro ⟨credit,time,ok⟩
  rw [settled_at g h credit time]
  exact ok

theorem visible (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k ys) :
    readBack (execute g xs b k).state = some ys ↔
      fee g xs ≤ b ∧ steps g xs ≤ k ∧ ys = spec g xs := by
  rw [(pairs ((connected g).steps xs b k)).result]
  exact delivers g h b k ys

def displays (g : Guest) (xs : Array UInt8) (b k : Nat) (ys : Bytes) :=
  ∃ n w, Direct.checkedAt g xs b k n w ∧
    readBack ⟨.done n,fun _ => none,w⟩ = some ys

theorem display (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k ys) :
    displays g xs b k ys ↔ fee g xs ≤ b ∧ steps g xs ≤ k ∧ ys = spec g xs := by
  rw [←delivers g h]
  unfold displays
  simp only [Direct.checked_iff,Direct.direct_air (connected g)]
  generalize trace g xs b k = s
  rcases s with ⟨p,r,w⟩
  cases p <;> simp [readBack,and_assoc]

end ExpressionTyped
