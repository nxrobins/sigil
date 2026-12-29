import Fallible.Execute

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def demand (v : Version) (k : Route) := k.storage + (emitOn v k).toNat

theorem charges (v xs) :
    fuel (predict v xs).trace = (classify xs).credits ∧
    size (predict v xs).trace = demand v (classify xs) := by
  match xs with
  | [] | [_] => exact ⟨rfl,rfl⟩
  | a::b::tail =>
    simp only [predict]
    have long := has_digits a b tail
    generalize classify (a::b::tail) = k at *
    cases k <;> cases v <;> simp [enter,work,Plan.prepend,passed,firstStop,terminal,emitOn,
      Route.valid,Route.credits,Route.storage,demand,fuel,size,fee,width] at *

theorem supply (v xs b m) : visible (predict v xs) b m =
    if (classify xs).credits ≤ b ∧ demand v (classify xs) ≤ m
    then some (predict v xs).output else none := by
  rw [visibility,(charges v xs).1,(charges v xs).2]

theorem maxima (xs) : (classify xs).credits ≤ 7 ∧
    demand .actual (classify xs) ≤ 36 ∧ demand .aligned (classify xs) ≤ 37 := by
  cases classify xs <;> simp [Route.credits,demand,Route.storage,emitOn,Route.valid]

theorem funded (xs) {b m : Nat} (credit : 7 ≤ b) (room : 37 ≤ m) :
    ∀ v, visible (predict v xs) b m = some (predict v xs).output := by
  intro v
  obtain ⟨h,r,s⟩ := maxima xs
  rw [supply,if_pos]
  exact ⟨by omega,by cases v <;> omega⟩

theorem tight : ∃ xs, (classify xs).credits = 7 ∧
    demand .actual (classify xs) = 36 ∧ demand .aligned (classify xs) = 37 :=
  ⟨[53,50],rfl,rfl,rfl⟩

-- A later refusal cannot roll back a debit or an older live record.
theorem refusal {xs v b m} (h : visible (predict v xs) b m = none) :
    let q := (predict v xs).trace
    let t := settle b m q
    Fits b m t.committed ∧ ∃ e rest, t.pending = some e ∧ q = t.committed ++ e :: rest ∧
      ¬Fits b m (t.committed ++ [e]) ∧ heap q = heap t.committed ++ bytes e ++ heap rest := by
  let q := (predict v xs).trace
  have ok := ordered b m q
  refine ⟨ok.affordable,?_⟩
  cases hp : (settle b m q).pending with
  | none => unfold visible at h; rw [if_pos hp] at h; contradiction
  | some e =>
    obtain ⟨⟨rest,hr⟩,bad⟩ := ok.first e hp
    refine ⟨e,rest,rfl,hr,bad,?_⟩
    have he := congrArg heap hr
    simpa [heap,List.flatMap_append] using he

theorem stored (xs v) :
    let p := predict v xs
    (heap p.trace).drop (classify xs).storage = p.output := by
  match xs with
  | [] | [_] => rfl
  | a::b::tail =>
    simp only [predict]
    have long := has_digits a b tail
    generalize classify (a::b::tail) = k at *
    have len : (heap (enter a.val b.val ++ work k)).length = k.storage := by
      rw [heap_width,size_join,paid_bytes]
      have he : size (enter a.val b.val) = 0 := rfl
      rw [he,Nat.zero_add]
    change (heap ((enter a.val b.val ++ work k) ++ (terminal v k).trace)).drop k.storage =
      (terminal v k).output
    have combine (q r : Trace) : heap (q ++ r) = heap q ++ heap r := by
      simp [heap,List.flatMap_append]
    rw [combine,List.drop_left' len]
    unfold terminal
    split <;> rfl

theorem one_page (xs v) (h : xs.length ≤ 4096) :
    1024 + xs.length + (heap (predict v xs).trace).length ≤ 65536 := by
  rw [heap_width,(charges v xs).2]
  obtain ⟨_,r,s⟩ := maxima xs
  cases v <;> omega

theorem feasible_word (xs v) (h : xs.length ≤ 4096) :
    packed xs (predict v xs) < 2^63 := by
  have bound := one_page xs v h
  rw [heap_width] at bound
  unfold packed
  split <;> rw [scaled_exact] <;> omega

end Fallible
