import Functional.Pilot.Rules

namespace Functional.Pilot

def firstLF (xs : Array UInt8) : Nat := xs.findIdx (· == 10)
def cost (xs : Array UInt8) : Nat := firstLF xs + 1
def resultSize (xs : Array UInt8) : Nat := min (cost xs) xs.size
def firstLine (xs : Array UInt8) := xs.extract 0 (resultSize xs)

/-- Keep the order and multiplicity of reads, debits and returns. The
    implementation may take different internal control paths. Newest first. -/
def visible : List Event → List Event
  | [] => []
  | .control _ :: t => visible t
  | e :: t => e :: visible t

def paid (xs : Array UInt8) : Nat → List Event
  | 0 => []
  | i+1 => .read (base + i) (xs[i]?.getD 0) :: .debit :: paid xs i

def finalTrace (xs : Array UInt8) : List Event :=
  .returned (packed (resultSize xs)) ::
    if firstLF xs < xs.size then paid xs (cost xs) else .debit :: paid xs xs.size

/-- Every adequate interpreter step bound must give the same terminal result.
    The debit immediately preceding each byte read is part of the contract. -/
def Meets (p : Program) (xs : Array UInt8) (budget bound : Nat) : Prop :=
  let start := initial p xs budget
  start.validStart p xs budget ∧
  if cost xs ≤ budget then
    ∃ t v, run p bound start = .done v t ∧
      v.toNat = 1024 * 2^32 + resultSize xs ∧ output t v = some (firstLine xs) ∧
      t.memory.bytes = xs ∧ t.fuel + cost xs = budget ∧ visible t.trace = finalTrace xs
  else
    ∃ t, run p bound start = .failed .exhausted t ∧
      t.memory.bytes = xs ∧ t.fuel = 0 ∧ visible t.trace = paid xs budget ∧
      t.frame.block = 1 ∧ t.frame.pc = 1

/-- A loop invariant is supplied by the program-specific proof. Each path
    obligation is a finite segment of the *actual* A0 run. No induction
    hypothesis is available inside a segment. -/
structure ScanVC (p : Program) where
  width : Nat
  width_ok : 0 < width ∧ width ≤ 11
  head : Array UInt8 → Nat → Nat → State → Prop
  enter (xs : Array UInt8) (f : Nat) :
    ∃ s, run p 2 (initial p xs f) = .next s ∧ head xs 0 f s
  advance (xs : Array UInt8) (hx : xs.size ≤ 4096) (i : Nat)
      (hi : i < xs.size) (miss : xs[i] ≠ 10) (f : Nat) (s : State)
      (pre : head xs i (f+1) s) :
    ∃ t, run p width s = .next t ∧ head xs (i+1) f t
  hit (xs : Array UInt8) (hx : xs.size ≤ 4096) (i : Nat)
      (hi : i < xs.size) (lf : xs[i] = 10) (f : Nat) (s : State)
      (pre : head xs i (f+1) s) :
    ∃ t, run p 13 s = .done (packed (i+1)) t ∧ t.memory.bytes = xs ∧
      t.fuel = f ∧ visible t.trace = .returned (packed (i+1)) :: paid xs (i+1)
  eof (xs : Array UInt8) (f : Nat) (s : State) (pre : head xs xs.size (f+1) s) :
    ∃ t, run p 6 s = .done (packed xs.size) t ∧ t.memory.bytes = xs ∧
      t.fuel = f ∧ visible t.trace = .returned (packed xs.size) :: .debit :: paid xs xs.size
  unpaid (xs : Array UInt8) (i : Nat) (s : State) (pre : head xs i 0 s) :
    ∃ t, run p 2 s = .failed .exhausted t ∧ t.memory.bytes = xs ∧ t.fuel = 0 ∧
      visible t.trace = paid xs i ∧ t.frame.block = 1 ∧ t.frame.pc = 1

theorem firstLF_bound (xs : Array UInt8) : firstLF xs ≤ xs.size := Array.findIdx_le_size

theorem before_first {xs : Array UInt8} {i : Nat} (h : i < firstLF xs) :
    xs[i]'(Nat.lt_of_lt_of_le h (firstLF_bound xs)) ≠ 10 := by
  have := Array.not_of_lt_findIdx (p := (· == 10)) (xs := xs) h
  simpa using! this

theorem found {xs : Array UInt8} (h : firstLF xs < xs.size) :
    xs[firstLF xs] = 10 := by
  exact eq_of_beq (Array.findIdx_getElem (p := (· == 10)) (xs := xs) (w := h))

/-- The distance to the first LF or end drops by one at each back edge.
    This establishes the invariant for every affordable prefix. -/
theorem reach {p : Program} (vc : ScanVC p) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget i : Nat) (hi : i ≤ firstLF xs) (hf : i ≤ budget) :
    ∃ t, run p (2 + i * vc.width) (initial p xs budget) = .next t ∧
      vc.head xs i (budget-i) t := by
  induction i with
  | zero => simpa using vc.enter xs budget
  | succ i ih =>
    obtain ⟨s, hs, inv⟩ := ih (by omega) (by omega)
    rw [show budget-i = budget-(i+1)+1 by omega] at inv
    have h := firstLF_bound xs
    obtain ⟨t, ht, post⟩ := vc.advance xs hx i (by omega) (before_first hi) _ s inv
    exact ⟨t, by rw [Nat.succ_mul, ← Nat.add_assoc, after hs, ht], post⟩

theorem enough_steps {p : Program} (vc : ScanVC p) {i n d bound : Nat}
    (hi : i ≤ n) (hd : d ≤ 13) (hb : 20 * (n+1) ≤ bound) :
    ∃ k, bound = 2 + i * vc.width + (d + k) := by
  have hw : i * vc.width ≤ n * 11 := Nat.mul_le_mul hi vc.width_ok.2
  exact ⟨bound - (2 + i * vc.width + d), by omega⟩

theorem success_output (xs : Array UInt8) (hx : xs.size ≤ 4096) (t : State)
    (hm : t.memory.bytes = xs) :
    (packed (resultSize xs)).toNat = 1024 * 2^32 + resultSize xs ∧
    output t (packed (resultSize xs)) = some (firstLine xs) := by
  have hs : resultSize xs ≤ xs.size := Nat.min_le_right _ _
  have hk := Nat.le_trans hs hx
  refine ⟨packed_exact _ hk, ?_⟩
  rw [packed_output _ _ (by rw [hm]; exact hs) hk, hm]
  rfl

theorem scan_sound {p : Program} (vc : ScanVC p) (hw : p.wf = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget bound : Nat)
    (hb : 20 * (xs.size+1) ≤ bound) : Meets p xs budget bound := by
  refine ⟨valid_launch budget hw hx, ?_⟩
  have hm := firstLF_bound xs
  by_cases hf : cost xs ≤ budget
  · rw [if_pos hf]
    unfold cost at hf
    obtain ⟨s, hs, inv⟩ := reach vc xs hx budget (firstLF xs) (by omega) (by omega)
    rw [show budget - firstLF xs = budget - (firstLF xs + 1) + 1 by omega] at inv
    by_cases hit : firstLF xs < xs.size
    · obtain ⟨t, ht, mem, fuel, trace⟩ := vc.hit xs hx _ hit (found hit) _ s inv
      obtain ⟨k, hk⟩ := enough_steps (d := 13) vc hm (by omega) hb
      obtain ⟨hw', out⟩ := success_output xs hx t mem
      have hr : resultSize xs = firstLF xs + 1 := Nat.min_eq_left hit
      refine ⟨t, packed (resultSize xs), ?_, hw', out, mem, ?_, ?_⟩
      · rw [hk, after hs, sequence, ht, hr]; rfl
      · unfold cost; omega
      · rw [finalTrace, if_pos hit, hr]; exact trace
    · have he : firstLF xs = xs.size := by omega
      rw [he] at inv hs
      obtain ⟨t, ht, mem, fuel, trace⟩ := vc.eof xs _ s inv
      obtain ⟨k, hk⟩ := enough_steps (i := xs.size) (d := 6) vc (by omega) (by omega) hb
      obtain ⟨hw', out⟩ := success_output xs hx t mem
      have hr : resultSize xs = xs.size := Nat.min_eq_right (by unfold cost; omega)
      refine ⟨t, packed (resultSize xs), ?_, hw', out, mem, ?_, ?_⟩
      · rw [hk, after hs, sequence, ht, hr]; rfl
      · unfold cost; omega
      · rw [finalTrace, if_neg hit, hr]; exact trace
  · rw [if_neg hf]
    unfold cost at hf
    obtain ⟨s, hs, inv⟩ := reach vc xs hx budget budget (by omega) (by omega)
    rw [Nat.sub_self] at inv
    obtain ⟨t, ht, post⟩ := vc.unpaid xs budget s inv
    obtain ⟨k, hk⟩ := enough_steps (i := budget) (d := 2) vc (by omega) (by omega) hb
    exact ⟨t, by rw [hk, after hs, sequence, ht]; rfl, post⟩

end Functional.Pilot
