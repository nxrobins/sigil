import Functional.Wasm.SpecTable
import Functional.Wasm.Check

/- Inductive, compositional productions for the image of the pilot.
   Judgments consume exactly the listed terminal bytes, with no decoder,
   encoder or checker in their definitions. Only the constructors used by
   these derivations are needed (soundness in the acceptance direction). -/
namespace Functional.Wasm.Spec

open Equation

/-- The selected BuN and BsN productions are data from the pinned
    grammar. Recursive premises use the upstream residual width, and
    every result and side condition is evaluated over integers. -/
inductive Groups (stop : Clause) (residual : Expr) (next : Clause) :
    Nat → Nat → Bytes → Prop where
  | last {w n : Nat} {b : UInt8} (checked : stop.apply w b.toNat 0 = some n) :
      Groups stop residual next w n [b]
  | more {w n v bs} {b : UInt8}
      (tail : Groups stop residual next (residual.run w 0 0 inert).toNat n bs)
      (checked : next.apply w b.toNat n = some (v : Nat)) :
      Groups stop residual next w v (b::bs)

def BU := Groups unsignedLast unsignedWidth unsignedMore
def BS := Groups signedLast signedWidth signedMore

/-- The pilot uses only the nonnegative signed groups and inverse clause. -/
def BI (w n : Nat) (bs : Bytes) : Prop :=
  BS w n bs ∧ inverse.apply w n 0 = some n

theorem more_groups {w n bs} {b : UInt8} {stop : Clause}
    (high : 128 ≤ b.toNat) (width : 7 < w)
    (tail : Groups stop unsignedWidth unsignedMore (w-7) n bs) :
    Groups stop unsignedWidth unsignedMore w (128*n + (b.toNat-128)) (b::bs) := by
  apply Groups.more (n := n)
  · rwa [show (unsignedWidth.run w 0 0 inert).toNat = w-7 from Int.toNat_sub w 7]
  · simp [Clause.apply,unsignedMore,Expr.run,Test.run]
    omega

theorem small_unsigned {n w : Nat} (h : n < 128) (hw : n < 2^w) :
    BU w n [n.toUInt8] := by
  have eq : n.toUInt8.toNat = n := by simp; omega
  apply Groups.last
  simp only [eq]
  simp [Clause.apply,unsignedLast,Expr.run,Test.run]
  exact ⟨by omega, by simpa using Int.ofNat_lt.mpr hw⟩

theorem derives_u (n : Nat) (h : n < 16384) : BU 32 n (u n) := by
  unfold u
  split
  · exact small_unsigned (by omega) (by omega)
  · have d := more_groups (stop := unsignedLast) (w := 32) (b := (128 + n % 128).toUInt8)
      (by simp; omega) (by decide)
      (small_unsigned (n := n / 128) (by omega) (by omega))
    rwa [show 128 * (n/128) + ((128 + n%128).toUInt8.toNat-128) = n by simp; omega] at d

def fitsSigned : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, w, n =>
    if n < 64 then decide (n < 2^(w-1))
    else decide (7 < w) && fitsSigned k (w-7) (n/128)

theorem positive_groups (k w n : Nat) (h : fitsSigned k w n = true) :
    BS w n (signed k n) ∧ n < 2^(w-1) := by
  induction k generalizing w n with
  | zero => contradiction
  | succ k ih =>
    rw [fitsSigned] at h
    rw [signed]
    split
    · rename_i hn
      rw [if_pos hn,decide_eq_true_eq] at h
      have eq : n.toUInt8.toNat = n := by simp; omega
      refine ⟨Groups.last ?_,h⟩
      simp only [eq]
      simp [Clause.apply,signedLast,Expr.run,Test.run]
      exact ⟨by omega,by simpa using Int.ofNat_lt.mpr h⟩
    · rename_i hn
      rw [if_neg hn,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨tail,hfit⟩ := ih _ _ h.2
      have d := more_groups (stop := signedLast) (w := w) (b := (128 + n % 128).toUInt8)
        (by simp; omega) h.1 tail
      rw [show 128 * (n/128) + ((128 + n%128).toUInt8.toNat-128) = n by simp; omega] at d
      refine ⟨d,?_⟩
      rw [show w-1 = w-7-1+7 by omega,Nat.pow_add]
      exact Nat.lt_mul_of_div_lt hfit (by decide)

theorem derives_signed (k w n : Nat) (h : fitsSigned k w n = true) :
    BI w n (signed k n) := by
  obtain ⟨groups,fit⟩ := positive_groups k w n h
  refine ⟨groups,?_⟩
  simp [Clause.apply,inverse,Expr.run,Test.run]
  simpa using Int.ofNat_lt.mpr fit

/-- Bmemarg specializes to memory zero, alignment exponent zero and
    offset zero. Its offset uses Bu64 even for a memory32 declaration. -/
def Immediate (i : Inst) (xs : Bytes) : Prop :=
  match i with
  | .get x | .set x | .call x | .br x | .brIf x => BU 32 x xs
  | .const32 v => BI 32 v xs
  | .const64 v => BI 64 v xs
  | .load8 => ∃ a o, BU 32 0 a ∧ BU 64 0 o ∧ 0 < 2^implicitMemoryBits ∧ xs = a ++ o
  | .add | .mul | .ltS | .eq | .eqz | .wrap | .extend | .ret => xs = []

inductive Stream : Code → Bytes → Prop where
  | nil : Stream .stop []
  | cons {i k bs xs} (arg : Immediate i bs) (rest : Stream k xs) :
      Stream (.op i k) ((opcode i :: bs) ++ xs)
  | block {b k bs xs} (inner : Stream b bs) (rest : Stream k xs) :
      Stream (.block b k) ([blockByte,emptyByte] ++ bs ++ [endByte] ++ xs)
  | loop {b k bs xs} (inner : Stream b bs) (rest : Stream k xs) :
      Stream (.loop b k) ([loopByte,emptyByte] ++ bs ++ [endByte] ++ xs)
  | cond {t f k ts fs xs} (yes : Stream t ts) (no : Stream f fs) (rest : Stream k xs) :
      Stream (.cond t f k)
        ([ifByte,emptyByte] ++ ts ++ [elseByte] ++ fs ++ [endByte] ++ xs)

def fitsAtom : Inst → Bool
  | .get x | .set x | .call x | .br x | .brIf x => decide (x < 16384)
  | .const32 v => fitsSigned 5 32 v
  | .const64 v => fitsSigned 5 64 v
  | _ => true

def fitsCode : Code → Bool
  | .stop => true
  | .op i k => fitsAtom i && fitsCode k
  | .block b k | .loop b k => fitsCode b && fitsCode k
  | .cond t f k => fitsCode t && fitsCode f && fitsCode k

theorem atom_bytes (i : Inst) (h : fitsAtom i = true) :
    ∃ bs, Immediate i bs ∧ instruction i = opcode i :: bs := by
  cases i
  all_goals first
    | exact ⟨_, derives_u _ (of_decide_eq_true h), rfl⟩
    | exact ⟨_, derives_signed 5 _ _ h, rfl⟩
    | exact ⟨[], rfl, rfl⟩
    | exact ⟨[0,0], ⟨[0],[0],small_unsigned (n := 0) (by decide) (by decide),
        small_unsigned (n := 0) (by decide) (by decide),by decide,rfl⟩,rfl⟩

theorem derives_stream (c : Code) (h : fitsCode c = true) :
    Stream c (instructions c) := by
  induction c with
  | stop => exact .nil
  | op i k ih =>
    obtain ⟨hi,hk⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨bs,hb,he⟩ := atom_bytes i hi
    rw [instructions,he]
    exact .cons hb (ih hk)
  | block b k ib ik =>
    simp only [fitsCode,Bool.and_eq_true] at h
    exact .block (ib h.1) (ik h.2)
  | loop b k ib ik =>
    simp only [fitsCode,Bool.and_eq_true] at h
    exact .loop (ib h.1) (ik h.2)
  | cond t f k it if' ik =>
    simp only [fitsCode,Bool.and_eq_true] at h
    exact .cond (it h.1.1) (if' h.1.2) (ik h.2)

end Functional.Wasm.Spec
