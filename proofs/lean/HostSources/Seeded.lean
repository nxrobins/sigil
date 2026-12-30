namespace HostSources

abbrev Bytes := List UInt8
abbrev cap := 65536

/-- Fixed test source only. A call consumes whole 64-bit words. -/
def step (s : UInt64) : UInt64 :=
  let a := s ^^^ (s <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def little (x : UInt64) : Bytes :=
  (List.range 8).map fun j => (x >>> UInt64.ofNat (8*j)).toUInt8

def block (s : UInt64) : Bytes := little (s * 0x2545f4914f6cdd1d)

def blocks : Nat → UInt64 → Bytes
  | 0, _ => []
  | n+1, s => block (step s) ++ blocks n (step s)

def advance : Nat → UInt64 → UInt64
  | 0, s => s
  | n+1, s => advance n (step s)

def count (n : Nat) := (n + 7) / 8

def seeded (s : UInt64) (n : Nat) := (blocks (count n) s).take n

theorem eight (x) : (little x).length = 8 := by simp [little]

theorem size (s n) : (blocks n s).length = 8 * n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [blocks,List.length_append,ih,block,eight]; omega

theorem exact_length (s n) : (seeded s n).length = n := by
  rw [seeded,List.length_take,size]
  unfold count
  omega

theorem append_state (s n m) :
    advance (n+m) s = advance m (advance n s) ∧
    blocks (n+m) s = blocks n s ++ blocks m (advance n s) := by
  induction n generalizing s with
  | zero => simp [advance,blocks]
  | succ n ih =>
    rw [Nat.succ_add,advance,advance,blocks,blocks,(ih _).1,(ih _).2,List.append_assoc]
    exact ⟨rfl,rfl⟩

/-- Independent loop form of the byte producer. Each trip takes only
    remaining bytes, including on the final short chunk. -/
def fill : Nat → UInt64 → Nat → UInt64 × Bytes
  | 0,s,_ => (s,[])
  | k+1,s,n =>
    if n = 0 then (s,[])
    else
      let x := step s
      let tail := fill k x (n-8)
      (tail.1,(block x).take (min 8 n) ++ tail.2)

theorem fill_agrees (s n k) (budget : count n = k) :
    fill k s n = (advance k s,(blocks k s).take n) := by
  induction k generalizing n s with
  | zero => simp [fill,advance,blocks]
  | succ k ih =>
    have nonempty : n ≠ 0 := by unfold count at budget; omega
    have rest : count (n-8) = k := by unfold count at *; omega
    rw [fill,if_neg nonempty]
    simp only [ih _ _ rest,advance,blocks,List.take_append,block,eight]
    by_cases h : 8 ≤ n
    · have full : ∀ x, (little x).take n = little x :=
        fun _ => List.take_of_length_le (by rw [eight]; exact h)
      rw [Nat.min_eq_left h,full,List.take_of_length_le (by rw [eight]; decide)]
    · rw [Nat.min_eq_right (by omega)]

theorem consumed (s n) :
    fill (count n) s n = (advance (count n) s,seeded s n) :=
  fill_agrees s n _ rfl

theorem one (s) : advance (count 1) s = step s := rfl

theorem discard :
    seeded 1 1 ++ seeded (advance (count 1) 1) 1 ≠ seeded 1 2 := by decide +kernel

end HostSources
