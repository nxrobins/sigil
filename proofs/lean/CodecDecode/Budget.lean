import CodecDecode.Block
import CodecDecode.Stream
import CodecDecode.Return

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def tool : Kind → Tool
  | .block => .decode
  | .stream => .streamDecode

def plan : Kind → Array Byte → Report
  | .block => forecastB
  | .stream => forecastS

def endTime (t : Kind) (xs : Array Byte) := (plan t xs).steps+1
def chargeDue (t : Kind) (xs : Array Byte) := (plan t xs).fee
def trace (t : Kind) (xs : Array Byte) := (plan t xs).history xs
def doneAt (t : Kind) (xs : Array Byte) (b : Nat) :=
  reached (tool t) xs b (endTime t xs)
def result (xs : Array Byte) := tag (Codec.Block.decode xs.toList)

theorem predict (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464) :
    Prediction (tool t) xs (if t = .block then 28692 else 60109)
      (if t = .block then 6831 else 10929) (plan t xs) := by
  cases t
  · exact blockRun hx
  exact streamRun hx

theorem page (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464) :
    1024+xs.size+(tool t).space xs.size ≤ 10587 := by
  cases t <;> simp only [tool,Tool.space] <;> omega

structure Paid (t : Kind) (xs : Array Byte) (b : Nat) : Prop where
  live : (reached (tool t) xs b (plan t xs).steps).phase = .live (plan t xs).pc
  done : (doneAt t xs b).phase = .done (packed xs (result xs).length)
  read : readResult (doneAt t xs b) = some (result xs)
  state : (doneAt t xs b).world = ⟨xs,some (filled (plan t xs).bytes ((tool t).space xs.size)),
    b-chargeDue t xs,trace t xs⟩

theorem paid (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464) {b : Nat}
    (enough : chargeDue t xs ≤ b) : Paid t xs b := by
  have p := predict t hx
  obtain ⟨room,r,pre,keys⟩ := p.run (b-chargeDue t xs)
  rw [show b-chargeDue t xs+(plan t xs).fee = b from Nat.sub_add_cancel enough] at pre
  have cap := page t hx
  have space : 1024+xs.size+(tool t).space xs.size ≤ 65536 := by omega
  have kind : tool t = .decode ∨ tool t = .streamDecode := by cases t <;> simp [tool]
  obtain ⟨u,eq⟩ := deliver (b := b-chargeDue t xs) kind space room keys
  have last : doneAt t xs b = returned u xs (plan t xs).bytes ((tool t).space xs.size)
      (b-chargeDue t xs) ((plan t xs).word xs) ((plan t xs).exitLog xs) := by
    unfold doneAt reached endTime
    rw [substitution]
    exact (combine _ _ _ _).trans ((congrArg (advance (tool t) 1) pre).trans eq)
  constructor
  · unfold reached
    rw [substitution]; exact congrArg State.phase pre
  · rw [last]; simp only [returned,Report.word,p.result,result]
  · rw [last,result,←p.result]; exact visibleTag room space
  rw [last]
  rfl

theorem debits (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464) :
    spent (trace t xs) = chargeDue t xs := by
  let b := chargeDue t xs
  have h : Allowed (tool t) xs b (doneAt t xs b).world := by
    unfold doneAt reached
    rw [agree]
    exact run_ok _ _ _ (by simp [begin,Allowed,spent])
  rw [(paid t hx (Nat.le_refl b)).state] at h
  simpa [b] using h.2.1

structure Short (t : Kind) (xs : Array Byte) (b : Nat) : Prop where
  stopped : (doneAt t xs b).phase = .exhausted
  hidden : readResult (doneAt t xs b) = none
  credit : (doneAt t xs b).world.credit = 0
  order : (doneAt t xs b).world.log = .refused :: strip (chargeDue t xs-b) (trace t xs)
  memory : (doneAt t xs b).world.output =
    image (delta xs) (strip (chargeDue t xs-b) (trace t xs))

theorem unpaid (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464) {b : Nat}
    (low : b < chargeDue t xs) : Short t xs b := by
  have h : (doneAt t xs (chargeDue t xs)).world.log = trace t xs :=
    congrArg Store.log (paid t hx (Nat.le_refl _)).state
  unfold doneAt at h
  have due : b < spent (reached (tool t) xs (chargeDue t xs) (endTime t xs)).world.log := by
    rwa [h,debits t hx]
  obtain ⟨stop,credit,order⟩ := first_unpaid _ _ _ _ _ (Nat.le_of_lt low) due
  obtain ⟨_,hidden,mem⟩ := memory_refused (Nat.le_of_lt low) due
  rw [h,debits t hx] at order mem
  exact ⟨stop,hidden,credit,order,mem⟩

theorem stops (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464) (b : Nat) :
    (∃ v, (doneAt t xs b).phase = .done v) ∨ (doneAt t xs b).phase = .exhausted := by
  rcases show chargeDue t xs ≤ b ∨ b < chargeDue t xs by omega with enough|low
  · exact .inl ⟨_,(paid t hx enough).done⟩
  exact .inr (unpaid t hx low).stopped

end Codec.Decoders
