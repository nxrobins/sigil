import Functional.Wasm.Machine

namespace Functional.Wasm

open Pilot

/-- Contents of temporary locals may vary across the back edge. Every
    temporary read in a new iteration is preceded by a fresh write. -/
structure Scratch where
  a : Value := .i32 0
  b : Value := .i32 0
  c : Value := .i64 0
  d : Value := .i64 0
  e : Value := .i64 0
  g : Value := .i64 0
  h : Value := .i64 0

def fresh : Layout → Scratch
  | .normal => {}
  | .early => { b := .i64 0, e := .i32 0 }

def regs (l : Layout) (n : Nat) (counter : Word) (r : Scratch) : Stack :=
  [.i64 (word base),.i64 (word n),.i64 counter,r.a,r.b,r.c,r.d,r.e,r.g,
    .i64 0,.i64 0,.i64 0,.i64 0] ++
    match l with
    | .normal => [r.h,.i64 0,.i64 0,.i64 0]
    | .early => [.i64 0,.i64 0]

def outer (l : Layout) : Label := ⟨exitCode l,exitCode l⟩
def header (l : Layout) := Code.loop (loopCode l) .stop
def labels (l : Layout) : List Label := [⟨.stop, header l⟩,outer l]

def point (l : Layout) (xs : Array UInt8) (i f : Nat) (r : Scratch) : Config :=
  ⟨.live (header l) [outer l] (regs l xs.size (word i) r) [],f,paid xs i⟩

def paidPoint (l : Layout) (xs : Array UInt8) (i f : Nat) (r : Scratch) : Config :=
  let locals := regs l xs.size (word i) {r with a := bit ((word i).slt (word xs.size))}
  ⟨.live (branchCode l) (labels l) locals [], f, .debit :: paid xs i⟩

theorem enter (l : Layout) (xs : Array UInt8) (f : Nat) :
    walk xs 3 (start (lineBody l) xs f) = point l xs 0 f (fresh l) := by
  cases l <;> rfl

theorem unpaid (l : Layout) (xs : Array UInt8) (i : Nat) (r : Scratch) :
    walk xs 7 (point l xs i 0 r) = ⟨.halt .exhausted,0,paid xs i⟩ := by
  cases l <;> rfl

theorem paid_header (l : Layout) (xs : Array UInt8) (i f : Nat) (r : Scratch) :
    walk xs 7 (point l xs i (f+1) r) = paidPoint l xs i f r := by
  cases l <;> rfl

theorem eof (l : Layout) (xs : Array UInt8) (f : Nat) (r : Scratch) :
    walk xs 22 (point l xs xs.size (f+1) r) =
      ⟨.halt (.returned (packed xs.size)), f,
        .returned (packed xs.size) :: .debit :: paid xs xs.size⟩ := by
  rw [show 22 = 7+15 from rfl, compose, paid_header]
  unfold paidPoint
  rw [show bit ((word xs.size).slt (word xs.size)) = .i32 0 by
    simp [bit, BitVec.slt_iff_toInt_lt]]
  cases l <;> rfl

def beforeLoad (l : Layout) (xs : Array UInt8) (i f : Nat) (r : Scratch) : Config :=
  ⟨.live (loadCode l) (labels l) (regs l xs.size (word i) {r with a := .i32 1}) [],
    f, .debit :: paid xs i⟩

theorem branch (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (f : Nat) (r : Scratch) :
    walk xs 10 (point l xs i (f+1) r) = beforeLoad l xs i f r := by
  rw [show 10 = 7+3 from rfl, compose, paid_header]
  unfold paidPoint
  rw [show bit ((word i).slt (word xs.size)) = .i32 1 by
    simp [bit, BitVec.slt_iff_toInt_lt, signed_small xs.size hx,
      signed_small i (by omega), hi]]
  cases l <;> rfl

def loaded (l : Layout) (i : Nat) (b : UInt8) (r : Scratch) : Scratch :=
  match l with
  | .normal => { r with a := .i32 1, c := .i64 (word b.toNat), d := .i64 (word base + word i) }
  | .early => { r with a := .i32 1, b := .i64 (word b.toNat), c := .i64 (word base + word i) }

def afterLoad (l : Layout) (xs : Array UInt8) (i f : Nat) (r : Scratch) : Config :=
  let locals := regs l xs.size (word i) (loaded l i (xs[i]?.getD 0) r)
  ⟨.live (testCode l) (labels l) locals [], f, paid xs (i+1)⟩

theorem load_at (xs : Array UInt8) (hx : xs.size ≤ 4096) (i : Nat) (hi : i < xs.size)
    (k : Code) (lbl : List Label) (ls : Stack) (f : Nat) :
    walk xs 2 ⟨.live (.op .load8 (.op .extend k)) lbl ls
      [.i32 ((word base + word i).truncate 32)],f,.debit :: paid xs i⟩ =
      ⟨.live k lbl ls [.i64 (word (xs[i]?.getD 0).toNat)],f,paid xs (i+1)⟩ := by
  have addr : ((word base + word i).truncate 32).toNat = base+i := by
    simp [word, base, BitVec.toNat_add]
    omega
  have read : page xs (base+i) = some (xs[i]?.getD 0) := by
    simp [page, base, show 1024+i < 65536 by omega, show ¬ 1024+i < 1024 by omega]
  have ext (b : UInt8) : (BitVec.ofNat 32 b.toNat).zeroExtend 64 = word b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  simp only [walk, step, instructionStep, addr, read, ext, paid]

theorem load (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (f : Nat) (r : Scratch) :
    walk xs 9 (beforeLoad l xs i f r) = afterLoad l xs i f r := by
  let a := if l = .normal then 6 else 5
  let ls := regs l xs.size (word i) (match l with
    | .normal => {r with a := .i32 1, d := .i64 (word base + word i)}
    | .early => {r with a := .i32 1, c := .i64 (word base + word i)})
  let k := Code.op (.set (a-1)) (testCode l)
  have h : walk xs 6 (beforeLoad l xs i f r) =
      ⟨.live (.op .load8 (.op .extend k)) (labels l) ls
        [.i32 ((word base + word i).truncate 32)],f,.debit :: paid xs i⟩ := by
    cases l <;> rfl
  rw [show 9 = 6+(2+1) from rfl, compose, h, compose, load_at xs hx i hi]
  cases l <;> rfl


def testWidth : Layout → Nat
  | .normal => 7
  | .early => 13

def comparison (b : UInt8) := bit (word b.toNat == 10)

def atCond (l : Layout) (xs : Array UInt8) (i f : Nat) (r : Scratch) (v : Value) : Config :=
  let a := loaded l i (xs[i]?.getD 0) r
  match l with
  | .normal =>
    let locals := regs .normal xs.size (word i) {a with b := v, e := .i64 10}
    ⟨.live (.cond (foundCode .normal) .stop missCode) (labels l) locals [v], f, paid xs (i+1)⟩
  | .early =>
    let locals := regs .early xs.size (word i + 1) {a with d := .i64 1, e := v, g := .i64 10}
    ⟨.live (.cond (foundCode .early) (.op (.br 1) .stop) .stop) (labels l) locals [v],
      f, paid xs (i+1)⟩

theorem test (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (f : Nat) (r : Scratch) :
    walk xs (10 + (9 + testWidth l)) (point l xs i (f+1) r) =
      atCond l xs i f r (comparison xs[i]) := by
  rw [compose, branch l xs hx i hi, compose, load l xs hx i hi]
  have h : xs[i] = xs[i]?.getD 0 := by simp [hi]
  rw [h]
  cases l <;> rfl

theorem increment (i : Nat) : word i + 1 = word (i+1) := by
  exact (BitVec.ofNat_add ..).symm

theorem hit (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (he : xs[i] = 10) (f : Nat) (r : Scratch) :
    walk xs 45 (point l xs i (f+1) r) =
      ⟨.halt (.returned (packed (i+1))), f, .returned (packed (i+1)) :: paid xs (i+1)⟩ := by
  let width := if l = .normal then 19 else 13
  rw [show 45 = 10+(9+testWidth l)+width by cases l <;> rfl,
      compose, test l xs hx i hi, he]
  rw [show packed (i+1) = word base * 4294967296 + (word i + 1) by rw [increment]; rfl]
  cases l with
  | early => rfl
  | normal =>
    rw [← BitVec.add_assoc]
    rfl

def stride : Layout → Nat
  | .normal => 35
  | .early => 34

def nextRegs (l : Layout) (xs : Array UInt8) (i : Nat) (r : Scratch) : Scratch :=
  let a := loaded l i (xs[i]?.getD 0) r
  match l with
  | .normal => {a with b := .i32 0, e := .i64 10, h := .i64 1}
  | .early => {a with d := .i64 1, e := .i32 0, g := .i64 10}

theorem miss (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (i : Nat) (hi : i < xs.size) (he : xs[i] ≠ 10) (f : Nat) (r : Scratch) :
    walk xs (stride l) (point l xs i (f+1) r) =
      point l xs (i+1) f (nextRegs l xs i r) := by
  have h : comparison xs[i] = .i32 0 := by
    have h := byte_equal xs[i]
    rw [if_neg he] at h
    unfold flag at h
    unfold comparison bit
    split at h
    · contradiction
    · simp_all
  let width := if l = .normal then 9 else 2
  rw [show stride l = 10+(9+testWidth l)+width by cases l <;> rfl,
      compose, test l xs hx i hi, h]
  unfold point
  rw [← increment]
  cases l <;> rfl


theorem reach (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget i : Nat) (hi : i ≤ firstLF xs) (hf : i ≤ budget) :
    ∃ r, walk xs (3 + i * stride l) (start (lineBody l) xs budget) =
      point l xs i (budget-i) r := by
  induction i with
  | zero => exact ⟨fresh l, by simpa using enter l xs budget⟩
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih (by omega) (by omega)
    have h := firstLF_bound xs
    rw [show budget-i = budget-(i+1)+1 by omega] at hr
    refine ⟨nextRegs l xs i r, ?_⟩
    rw [Nat.succ_mul, ← Nat.add_assoc, compose, hr, miss l xs hx i (by omega) (before_first hi)]

def answer (xs : Array UInt8) (budget : Nat) : Config :=
  if cost xs ≤ budget then
    ⟨.halt (.returned (packed (resultSize xs))), budget - cost xs, finalTrace xs⟩
  else ⟨.halt .exhausted, 0, paid xs budget⟩

theorem finish (l : Layout) (xs : Array UInt8) (budget bound i d : Nat)
    (hi : i ≤ xs.size) (hd : d ≤ 45) (hb : 48 * (xs.size+1) ≤ bound)
    {r : Scratch} {result : Result} {f : Nat} {tr : List Event}
    (hr : walk xs (3 + i * stride l) (start (lineBody l) xs budget) =
      point l xs i (budget-i) r)
    (ht : walk xs d (point l xs i (budget-i) r) = ⟨.halt result,f,tr⟩) :
    walk xs bound (start (lineBody l) xs budget) = ⟨.halt result,f,tr⟩ := by
  have hw : i * stride l ≤ xs.size * 35 :=
    Nat.mul_le_mul hi (by cases l <;> decide)
  let k := 3 + i * stride l + d
  rw [← Nat.add_sub_of_le (show k ≤ bound by unfold k; omega), compose]
  unfold k
  rw [compose xs (3 + i * stride l), hr, ht, halted]

theorem line_walk (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget bound : Nat)
    (hb : 48 * (xs.size+1) ≤ bound) :
    walk xs bound (start (lineBody l) xs budget) = answer xs budget := by
  have hm := firstLF_bound xs
  unfold answer
  by_cases hf : cost xs ≤ budget
  · rw [if_pos hf]
    unfold cost at hf
    obtain ⟨r, hr⟩ := reach l xs hx budget (firstLF xs) (by omega) (by omega)
    by_cases foundLF : firstLF xs < xs.size
    · have he : resultSize xs = firstLF xs+1 := Nat.min_eq_left foundLF
      rw [finalTrace, if_pos foundLF, he]
      apply finish l xs budget bound (firstLF xs) 45 hm (by decide) hb hr
      rw [show budget-firstLF xs = budget-cost xs+1 by unfold cost; omega]
      exact hit l xs hx _ foundLF (found foundLF) _ r
    · have he : firstLF xs = xs.size := by omega
      rw [he] at hr
      have hs : resultSize xs = xs.size := Nat.min_eq_right (by unfold cost; omega)
      rw [finalTrace, if_neg foundLF, hs]
      apply finish l xs budget bound xs.size 22 (by omega) (by decide) hb hr
      rw [show budget-xs.size = budget-cost xs+1 by unfold cost; omega]
      exact eof l xs _ r
  · rw [if_neg hf]
    unfold cost at hf
    obtain ⟨r, hr⟩ := reach l xs hx budget budget (by omega) (by omega)
    apply finish l xs budget bound budget 7 (by omega) (by decide) hb hr
    rw [Nat.sub_self]
    exact unpaid l xs budget r

end Functional.Wasm
