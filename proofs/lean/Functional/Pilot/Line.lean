import Functional.Pilot.Scan

namespace Functional.Pilot

/-- The normal loop increments after a miss. The second loop increments
    before testing for LF and its false arm jumps straight to the header. -/
inductive Layout where
  | normal | early
deriving DecidableEq, Repr

open Layout

def lineCode : Layout → Program
  | normal =>
    ⟨[.i64,.i64,.i64,.flag,.flag] ++ List.replicate 12 .i64,
     [[.lit 2 0, .jump 1],
      [.lt 3 2 1, .loop 3 2 3],
      [.add 6 0 2, .load8 5 6, .lit 7 10, .eq 4 5 7, .branch 4 4 5 7],
      [.lit 16 4294967296, .mul 15 0 16, .add 14 15 1, .ret 14],
      [.lit 11 4294967296, .mul 10 0 11, .add 9 10 2, .lit 12 1, .add 8 9 12, .ret 8],
      [.jump 6],
      [.lit 13 1, .add 2 2 13, .jump 1]]⟩
  | early =>
    ⟨[.i64,.i64,.i64,.flag,.i64,.i64,.i64,.flag] ++ List.replicate 7 .i64,
     [[.lit 2 0, .jump 1],
      [.lt 3 2 1, .loop 3 2 3],
      [.add 5 0 2, .load8 4 5, .lit 6 1, .add 2 2 6, .lit 8 10, .eq 7 4 8, .branch 7 4 5 2],
      [.lit 14 4294967296, .mul 13 0 14, .add 12 13 1, .ret 12],
      [.lit 11 4294967296, .mul 10 0 11, .add 9 10 2, .ret 9],
      [.jump 1]]⟩

/-- Only temporary slots that can be live on a back edge need parameters. -/
structure Temps where
  v3 : Option Word := none
  v4 : Option Word := none
  v5 : Option Word := none
  v6 : Option Word := none
  v7 : Option Word := none
  v8 : Option Word := none
  v13 : Option Word := none

def registers (l : Layout) (n i : Nat) (a : Temps) (init : Bool := false) : Array (Option Word) :=
  match l with
  | normal => #[some (word base), some (word n), (if init then none else some (word i)),
    a.v3, a.v4, a.v5, a.v6, a.v7, a.v8, none, none, none, none, a.v13, none, none, none]
  | early => #[some (word base), some (word n), (if init then none else some (word i)),
    a.v3, a.v4, a.v5, a.v6, a.v7, a.v8, none, none, none, none, none, none]

def point (l : Layout) (xs : Array UInt8) (i f : Nat) (tr : List Event) (a : Temps)
    (block pc : Nat) : State :=
  ⟨⟨block, pc, registers l xs.size i a⟩, ⟨xs⟩, f, tr⟩

def invariant (l : Layout) (xs : Array UInt8) (i f : Nat) (s : State) : Prop :=
  ∃ tr a, visible tr = paid xs i ∧ s = point l xs i f tr a 1 0

theorem initial_point (l : Layout) (xs : Array UInt8) (f : Nat) :
    initial (lineCode l) xs f = ⟨⟨0,0,registers l xs.size 0 {} true⟩, ⟨xs⟩, f, []⟩ := by
  have he : #[some (word base), some (word xs.size)] ++
      Array.replicate ((lineCode l).types.length - 2) none = registers l xs.size 0 {} true := by
    apply Array.toList_inj.mp
    rw [Array.toList_append, Array.toList_replicate]
    cases l <;> rfl
  unfold initial
  exact congrArg (fun r => State.mk ⟨0,0,r⟩ ⟨xs⟩ f []) he

theorem enter_line (l : Layout) (xs : Array UInt8) (f : Nat) :
    ∃ s, run (lineCode l) 2 (initial (lineCode l) xs f) = .next s ∧ invariant l xs 0 f s := by
  rw [initial_point]
  refine ⟨point l xs 0 f [.control 1] {} 1 0, checked ?_, [.control 1], {}, rfl, rfl⟩
  cases l <;> rfl

theorem unpaid_line (l : Layout) (xs : Array UInt8) (i : Nat) (s : State)
    (pre : invariant l xs i 0 s) :
    ∃ t, run (lineCode l) 2 s = .failed .exhausted t ∧ t.memory.bytes = xs ∧ t.fuel = 0 ∧
      visible t.trace = paid xs i ∧ t.frame.block = 1 ∧ t.frame.pc = 1 := by
  obtain ⟨tr, a, ht, rfl⟩ := pre
  let b := flag ((word i).slt (word xs.size))
  refine ⟨point l xs i 0 tr { a with v3 := some b } 1 1, checked ?_, rfl, rfl, ht, rfl, rfl⟩
  cases l <;> rfl

theorem header_step (l : Layout) (xs : Array UInt8) (i f : Nat) (tr : List Event)
    (a : Temps) (b : Word) (h : flag ((word i).slt (word xs.size)) = b) :
    run (lineCode l) 2 (point l xs i (f+1) tr a 1 0) =
      .next (point l xs i f (.control (if b = 0 then 3 else 2) :: .debit :: tr)
        { a with v3 := some b } (if b = 0 then 3 else 2) 0) := by
  subst b
  apply checked
  cases l <;> rfl

theorem eof_line (l : Layout) (xs : Array UInt8) (f : Nat) (s : State)
    (pre : invariant l xs xs.size (f+1) s) :
    ∃ t, run (lineCode l) 6 s = .done (packed xs.size) t ∧ t.memory.bytes = xs ∧
      t.fuel = f ∧ visible t.trace = .returned (packed xs.size) :: .debit :: paid xs xs.size := by
  obtain ⟨tr, a, ht, rfl⟩ := pre
  have he : flag ((word xs.size).slt (word xs.size)) = 0 := by
    simp [flag, BitVec.slt_iff_toInt_lt]
  rw [show 6 = 2 + 4 from rfl, after (header_step l xs xs.size f tr a 0 he)]
  cases l <;> exact ⟨_, rfl, rfl, rfl, congrArg (fun rest =>
    Event.returned (packed xs.size) :: .debit :: rest) ht⟩

def addressTemps (l : Layout) (i : Nat) (a : Temps) : Temps :=
  match l with
  | normal => { a with v3 := some 1, v6 := some (word base + word i) }
  | early => { a with v3 := some 1, v5 := some (word base + word i) }

def byteTemps (l : Layout) (i : Nat) (a : Temps) (b : UInt8) : Temps :=
  match l with
  | normal => { addressTemps normal i a with v5 := some (word b.toNat) }
  | early => { addressTemps early i a with v4 := some (word b.toNat) }

theorem load_rule (p : Program) (s : State) (x y : Nat) (ptr : Word) (b : UInt8)
    (hop : fetch p s.frame = some (.load8 x y)) (hp : s.get y = some ptr)
    (hb : s.memory.read (ptr.toNat % 2^32) = some b) (t : State)
    (hput : ({ s with trace := .read (ptr.toNat % 2^32) b :: s.trace } : State).put x
      (word b.toNat) = .next t) :
    run p 1 s = .next t := by
  apply checked
  rw [conditions, hop]
  simp only [exec, hp, hb, word] at *
  rw [hput]
  rfl

theorem read_step (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (f : Nat) (tr : List Event) (a : Temps) :
    run (lineCode l) 4 (point l xs i (f+1) tr a 1 0) =
      .next (point l xs i f (.read (base+i) xs[i] :: .control 2 :: .debit :: tr)
        (byteTemps l i a xs[i]) 2 2) := by
  have h := header_step l xs i f tr a 1 (lt_small hi hx)
  rw [show 4 = 2 + 2 from rfl, after h]
  let s := point l xs i f (.control 2 :: .debit :: tr) (addressTemps l i a) 2 1
  have ha : run (lineCode l) 1
      (point l xs i f (.control 2 :: .debit :: tr) { a with v3 := some 1 } 2 0) =
      .next s := by apply checked; cases l <;> rfl
  change run (lineCode l) (1+1)
      (point l xs i f (.control 2 :: .debit :: tr) { a with v3 := some 1 } 2 0) = _
  rw [after ha]
  let slot := match l with | normal => 5 | early => 4
  refine load_rule (lineCode l) s slot (slot+1) (word base + word i) xs[i]
    ?_ ?_ (read_at xs i hi hx) _ ?_
  · cases l <;> rfl
  · cases l <;> rfl
  · have hw : (word base + word i).toNat % 2^32 = base+i := by
      simp [word, base, BitVec.toNat_add]
      omega
    rw [hw]
    cases l <;> rfl


def testTemps (l : Layout) (i : Nat) (a : Temps) (b : UInt8) (c : Word) : Temps :=
  match l with
  | normal => { byteTemps normal i a b with v4 := some c, v7 := some 10 }
  | early => { byteTemps early i a b with v6 := some 1, v7 := some c, v8 := some 10 }

def testWidth : Layout → Nat | normal => 3 | early => 5
def testIndex : Layout → Nat → Nat | normal, i => i | early, i => i+1

theorem test_step (l : Layout) (xs : Array UInt8) (i f : Nat)
    (tr : List Event) (a : Temps) (b : UInt8) (c : Word)
    (h : flag (word b.toNat == 10) = c) :
    run (lineCode l) (testWidth l) (point l xs i f tr (byteTemps l i a b) 2 2) =
      .next (point l xs (testIndex l i) f (.control (if c = 0 then 5 else 4) :: tr)
        (testTemps l i a b c) (if c = 0 then 5 else 4) 0) := by
  subst c
  apply checked
  cases l with
  | normal => rfl
  | early =>
    have hi : word (i+1) = word i + 1 := BitVec.ofNat_add _ _
    unfold point registers
    simp only [testIndex, hi]
    rfl

def stride : Layout → Nat | normal => 11 | early => 10
def backSteps : Layout → Nat | normal => 4 | early => 1

theorem back_step (l : Layout) (xs : Array UInt8) (i f : Nat)
    (tr : List Event) (a : Temps) :
    run (lineCode l) (backSteps l) (point l xs (testIndex l i) f tr a 5 0) =
      .next (point l xs (i+1) f
        (match l with | normal => .control 1 :: .control 6 :: tr | early => .control 1 :: tr)
        (match l with | normal => { a with v13 := some 1 } | early => a) 1 0) := by
  apply checked
  cases l with
  | early => rfl
  | normal =>
    have hi : word (i+1) = word i + 1 := BitVec.ofNat_add _ _
    unfold point registers
    simp only [hi]
    rfl

theorem advance_line (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (miss : xs[i] ≠ 10) (f : Nat) (s : State)
    (pre : invariant l xs i (f+1) s) :
    ∃ t, run (lineCode l) (stride l) s = .next t ∧ invariant l xs (i+1) f t := by
  obtain ⟨tr, a, ht, rfl⟩ := pre
  have he : flag (word xs[i].toNat == 10) = 0 := by rw [byte_equal, if_neg miss]
  have hw : stride l = 4 + (testWidth l + backSteps l) := by cases l <;> rfl
  rw [hw, after (read_step l xs hx i hi f tr a), after (test_step l xs i f _ a _ 0 he)]
  simp only [ite_true]
  rw [back_step]
  refine ⟨_, rfl, _, _, ?_, rfl⟩
  cases l <;> simp [visible, ht, paid, hi]

def returnSteps : Layout → Nat | normal => 6 | early => 4

set_option maxHeartbeats 600000 in
theorem hit_step (l : Layout) (xs : Array UInt8) (i f : Nat)
    (tr : List Event) (a : Temps) :
    ∃ t, run (lineCode l) (returnSteps l) (point l xs (testIndex l i) f tr a 4 0) =
        .done (packed (i+1)) t ∧ t.memory.bytes = xs ∧ t.fuel = f ∧
        t.trace = .returned (packed (i+1)) :: tr := by
  cases l with
  | normal =>
    have hi : packed (i+1) = packed i + 1 := by
      unfold packed
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [hi]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | early => exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem hit_line (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (lf : xs[i] = 10) (f : Nat) (s : State)
    (pre : invariant l xs i (f+1) s) :
    ∃ t, run (lineCode l) 13 s = .done (packed (i+1)) t ∧ t.memory.bytes = xs ∧
      t.fuel = f ∧ visible t.trace = .returned (packed (i+1)) :: paid xs (i+1) := by
  obtain ⟨tr, a, ht, rfl⟩ := pre
  have he : flag (word xs[i].toNat == 10) = 1 := by rw [byte_equal, if_pos lf]
  have hw : 13 = 4 + (testWidth l + returnSteps l) := by cases l <;> rfl
  rw [hw, after (read_step l xs hx i hi f tr a), after (test_step l xs i f _ a _ 1 he)]
  simp only [show (1 : Word) ≠ 0 by decide, ↓reduceIte]
  obtain ⟨t, hr, hm, hf, htr⟩ := hit_step l xs i f
    (.control 4 :: .read (base+i) xs[i] :: .control 2 :: .debit :: tr)
    (testTemps l i a xs[i] 1)
  exact ⟨t, hr, hm, hf, by simp [htr, visible, ht, paid, hi]⟩


def verifiedScan (l : Layout) : ScanVC (lineCode l) where
  width := stride l
  width_ok := by cases l <;> decide
  head := invariant l
  enter := enter_line l
  advance := advance_line l
  hit := hit_line l
  eof := eof_line l
  unpaid := unpaid_line l

theorem line_wf (l : Layout) : (lineCode l).wf = true := by
  cases l <;> decide +kernel

/-- Unconditional in the program. Both finite instruction images work
    for every in-domain byte array and every cooperative budget. -/
theorem line_correct (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget bound : Nat) (hb : 20 * (xs.size+1) ≤ bound) :
    Meets (lineCode l) xs budget bound :=
  scan_sound (verifiedScan l) (line_wf l) xs hx budget bound hb

end Functional.Pilot
