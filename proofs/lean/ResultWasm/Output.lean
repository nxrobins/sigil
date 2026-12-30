import ResultWasm.Prefixes
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem output_length (v xs) : (predict v xs).output.length = (emitOn v (classify xs)).toNat := by
  match xs with
  | [] | [_] => rfl
  | a::b::tail =>
    simp only [predict,Plan.prepend,terminal]
    split <;> simp_all

theorem address (v xs) : packed xs (predict v xs) / 4294967296 =
    if emitOn v (classify xs) then 1024 + xs.length + (classify xs).storage else 1024 := by
  rw [packed_result]
  simp only [packAt,fresh,Arena.bump,Slot.width,scaled_exact]
  split <;> omega

theorem read_result (v xs) (lim : xs.length ≤ 4096) :
    ResultLowering.readback xs.length (finalMem v xs).data (.scalar (packed xs (predict v xs))) =
      some (predict v xs).output := by
  have safe := one_page xs v lim
  have word := feasible_word xs v lim
  have tail := stored xs v
  have len := heap_width (predict v xs).trace
  rw [(charges v xs).2,demand] at len
  rw [(memory v xs).1]
  simp only [ResultLowering.readback,address,pack_length,output_length,
    Nat.not_le_of_lt word,Nat.not_lt_of_le safe,decide_false,Bool.false_or,Bool.false_eq_true,
    if_false]
  have n := output_length v xs
  cases hx : emitOn v (classify xs) <;> simp [hx] at n len ⊢
  · exact n
  · rw [len]
    simpa [Nat.add_assoc] using tail

def publish (xs : Input) (s : State) (pending : Option Signal) : Option (List Nat) :=
  match pending,s with
  | none,.returned w a => ResultLowering.readback xs.length a.data (.scalar w)
  | _,_ => none

def paid (v xs b m) := (meter b m (schedule v xs)).paid
def pending (v xs b m) := (meter b m (schedule v xs)).pending

theorem payment (v xs b m) : observed (paid v xs b m) =
    signals (settle b m (predict v xs).trace).committed ∧
    pending v xs b m = (settle b m (predict v xs).trace).pending.map refused :=
  ⟨congrArg Limit.paid (alignment v xs b m),congrArg Limit.pending (alignment v xs b m)⟩

theorem completion (v xs b m) : pending v xs b m = none ↔
    (classify xs).credits ≤ b ∧ demand v (classify xs) ≤ m := by
  simp only [(payment v xs b m).2,Option.map_eq_none_iff,completed,Fits,
    (charges v xs).1,(charges v xs).2]

theorem publishes (v xs b m t) (lim : xs.length ≤ 4096)
    (done : pending v xs b m = none →
      t = .returned (packed xs (predict v xs)) (finalMem v xs)) :
    publish xs t (pending v xs b m) = visible (predict v xs) b m := by
  simp only [supply,← completion]
  cases h : pending v xs b m with
  | some e => simp [publish]
  | none =>
    rw [done h]
    exact read_result v xs lim

end ResultWasm
