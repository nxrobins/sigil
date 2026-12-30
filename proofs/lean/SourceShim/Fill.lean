import HostSources.Seeded

namespace SourceShim.Fill
open HostSources

/-- Cost in normal fill_seeded MIR blocks. The head includes the
    outer condition. A short final chunk still advances a full word. -/
def head : List Nat := [1,2,3,4,5,6,7,8,9]
def storeByte : List Nat := [10,11,13,15,16,17,18]
def finish : List Nat := [10,11,14,19]

def work : Nat → Nat → Nat
  | 0,_ => 2
  | k+1,n =>
    if n = 0 then 2 else
      head.length + min 8 n * storeByte.length + finish.length + work k (n-8)

theorem cost (n k) (h : count n = k) : work k n = 2 + 13*k + 7*n := by
  induction k generalizing n with
  | zero => unfold count at h; rw [work]; omega
  | succ k ih =>
    unfold count at h
    have stepCount : count (n-8) = k := by unfold count; omega
    rw [work,if_neg (by omega),ih _ stepCount]
    change 9 + min 8 n * 7 + 4 + _ = _
    omega

/-- A stop just after committing a whole word already advances the
    generator, even if none of this word has reached the private buffer.
    The accepted call log records only completed fills. -/
def phase (x : UInt64) (k used : Nat) :=
  let word := advance (k+1) x
  (word, blocks k x ++ (block word).take used)

theorem interrupted {n k used : Nat} (x : UInt64) (pending : 8*k < n)
    (within : used ≤ min 8 (n-8*k)) (bound : n ≤ cap) :
    let p := phase x k used
    p.1 = advance (k+1) x ∧ p.2 = (seeded x n).take (8*k+used) ∧
    k+1 ≤ count n ∧ 8*k+used ≤ 65536 ∧
    ∀ j, j < used → j * 8 < 64 ∧ 8*k+j < n := by
  have endPos : 8*k+used ≤ n := by omega
  have rest : count n = k + (count n-k) := by unfold count; omega
  have next : count n-k = (count n-k-1)+1 := by unfold count; omega
  have remove (z : UInt64) (xs : Bytes) :
      (block z ++ xs).take used = (block z).take used := by
    rw [List.take_append,show (block z).length = 8 from eight _,Nat.sub_eq_zero_of_le (by omega)]
    simp
  refine ⟨rfl,?_,by unfold count; omega,by unfold cap at bound; omega,by intros; omega⟩
  simp only [phase,seeded,List.take_take,Nat.min_eq_left endPos]
  conv => rhs; rw [rest,(append_state ..).2,next,blocks,List.take_append,size]
  have complete : (blocks k x).length ≤ 8*k+used := by rw [size]; omega
  rw [List.take_of_length_le complete,Nat.add_sub_cancel_left,remove]
  have same := (append_state x k 1).1
  rw [same]
  rfl

theorem full (x n) :
    let y := fill (count n) x n
    y.1 = advance (count n) x ∧ y.2 = seeded x n ∧
    1 + work (count n) n = 3 + 13 * count n + 7*n := by
  simp only [consumed,cost _ _ rfl]
  exact ⟨trivial,trivial,by omega⟩

end SourceShim.Fill
