import Functional.Wasm.Typing
import Functional.Wasm.Builtins
import Functional.Wasm.Invocation

namespace Functional.Wasm.Spec

/-- A fresh 32-bit memory, one page. Placement is the embedding's only
    write. The store is immutable during reduction in this subset. -/
abbrev Memory := Nat → Option UInt8

def placed (xs : Array UInt8) : Memory := fun i =>
  if i < 65536 then
    if 1024 ≤ i ∧ i < 1024 + xs.size then xs[i-1024]? else some 0
  else none

theorem placed_page (xs : Array UInt8) : placed xs = page xs := by
  funext i
  unfold placed page base
  repeat' split
  all_goals try omega
  all_goals first
    | rfl
    | simp [show i-1024 < xs.size by omega]
    | simp [Array.getElem?_eq_none (show xs.size ≤ i-1024 by omega)]

open Equation

/-- Read the two ordered signed conversion clauses from the upstream table.
    The default is unreachable for operands of the selected width. -/
def signedValue (w i : Nat) : Int :=
  (nonnegative.apply w i 0 <|> negative.apply w i 0).getD 0

theorem signed_defined (w i : Nat) (hi : i < 2^w) :
    (nonnegative.apply w i 0 <|> negative.apply w i 0) =
    some (if i < 2^(w-1) then (i : Int) else (i : Int) - 2^w) := by
  by_cases h : i < 2^(w-1)
  · have hlo : (i : Int) < 2^(w-1) := by simpa using Int.ofNat_lt.mpr h
    simp [Clause.apply,nonnegative,Test.run,Expr.run,h,hlo]
  · have hlo : 2^(w-1) ≤ (i : Int) := by simpa using Int.ofNat_le.mpr (Nat.le_of_not_lt h)
    have hhi : (i : Int) < 2^w := by simpa using Int.ofNat_lt.mpr hi
    simp [Clause.apply,nonnegative,negative,Test.run,Expr.run,h,Int.not_lt.mpr hlo,hlo,hhi]

def truth (p : Bool) : Value :=
  .i32 (BitVec.ofNat size32 (if p then trueBit else falseBit))

theorem signed64_eq (a : Word) : signedValue size64 a.toNat = a.toInt := by
  unfold signedValue size64
  rw [signed_defined _ _ a.isLt]
  simp only [Option.getD_some,BitVec.toInt]
  split <;> split <;> first | rfl | omega

theorem compare_signed (a b : Word) :
    truth (ilt.run size64 a.toNat b.toNat signedValue) = bit (a.slt b) := by
  simp [ilt,Test.run,Expr.run,truth,bit,BitVec.slt_iff_toInt_lt,signed64_eq]
  split <;> rfl

theorem compare_words (a b : Word) :
    truth (ieq.run size64 a.toNat b.toNat inert) = bit (a == b) := by
  simp [ieq,Test.run,Expr.run,truth,bit,Int.natCast_inj,BitVec.toNat_inj]
  split <;> rfl

theorem compare_zero (a : BitVec 32) :
    truth (ieqz.run size32 a.toNat 0 inert) = bit (a == 0) := by
  simp [ieqz,Test.run,Expr.run,truth,bit,
    show a.toNat = 0 ↔ a = 0 from BitVec.toNat_inj (x := a) (y := 0)]
  split <;> rfl

theorem add_words (a b : Word) :
    BitVec.ofNat 64 (iadd.run size64 a.toNat b.toNat inert).toNat = a + b := by
  have eq : ((a.toNat : Int) + b.toNat) % 2^64 = ↑((a.toNat+b.toNat) % 2^64 : Nat) := by simp
  change BitVec.ofNat 64 (((a.toNat : Int) + b.toNat) % 2^64).toNat = _
  rw [eq,Int.toNat_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

theorem mul_words (a b : Word) :
    BitVec.ofNat 64 (imul.run size64 a.toNat b.toNat inert).toNat = a * b := by
  have eq : ((a.toNat : Int) * b.toNat) % 2^64 = ↑((a.toNat*b.toNat) % 2^64 : Nat) := by simp
  change BitVec.ofNat 64 (((a.toNat : Int) * b.toNat) % 2^64).toNat = _
  rw [eq,Int.toNat_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

theorem wrap_word (a : Word) :
    BitVec.ofNat 32 (Builtin.wrap size32 a.toNat) = a.truncate 32 := by
  rw [Builtin.wrap_mod]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate,size32]

theorem extend_word (a : BitVec 32) :
    BitVec.ofNat 64 (Builtin.extendU size32 a.toNat Builtin.scalar32) = a.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend,Builtin.extendU]

theorem load_page (xs : Array UInt8) (i : Nat) :
    Builtin.read8 (placed xs) i =
      (page xs i).map fun b => (b,BitVec.ofNat 32 b.toNat) := by
  rw [placed_page]
  exact Builtin.read8_eq _ i fun h => by simp [page,h]

/-- Focused representation of 4.3-execution.instructions. A region is
    inside a single frame and its implicit result label. Local labels
    are innermost first. A label's target is its branch continuation
    followed by its exit. The surrounding value stacks are all empty.
    invokeHost represents REF.FUNC_ADDR followed by CALL_REF. During
    escape only the count of remaining labels matters. The embedding
    records a refused debit as a distinguished trap. -/
inductive Focus where
  | region (code : Code) (labels : List Label) (locals values : Stack)
  | invokeHost (addr : Nat) (k : Code) (labels : List Label) (locals values : Stack)
  | escape (value : Option Word) (labels : Nat)
  | finished (r : Result)
  | unsupported

structure Redex where
  focus : Focus
  credit : Nat
  events : List Event

/-- The pilot has identity function addresses. Unknown operations,
    malformed stacks and out-of-page loads are outside the reduction
    fragment. Constants move the focus past a value without a guest effect. -/
def operation (mem : Memory) (i : Inst) (k : Code) (labels : List Label)
    (ls vs : Stack) (f : Nat) (tr : List Event) : Redex :=
  let put := fun v => Redex.mk (.region k labels ls v) f tr
  let bad := Redex.mk .unsupported f tr
  match i, vs with
  | .const32 n, v => put (.i32 (BitVec.ofNat 32 n) :: v)
  | .const64 n, v => put (.i64 (BitVec.ofNat 64 n) :: v)
  | .add, .i64 b :: .i64 a :: v =>
    put (.i64 (BitVec.ofNat 64 (iadd.run size64 a.toNat b.toNat inert).toNat) :: v)
  | .mul, .i64 b :: .i64 a :: v =>
    put (.i64 (BitVec.ofNat 64 (imul.run size64 a.toNat b.toNat inert).toNat) :: v)
  | .ltS, .i64 b :: .i64 a :: v => put (truth (ilt.run size64 a.toNat b.toNat signedValue) :: v)
  | .eq, .i64 b :: .i64 a :: v => put (truth (ieq.run size64 a.toNat b.toNat inert) :: v)
  | .eqz, .i32 a :: v => put (truth (ieqz.run size32 a.toNat 0 inert) :: v)
  | .wrap, .i64 a :: v => put (.i32 (BitVec.ofNat 32 (Builtin.wrap size32 a.toNat)) :: v)
  | .extend, .i32 a :: v =>
    put (.i64 (BitVec.ofNat 64 (Builtin.extendU size32 a.toNat Builtin.scalar32)) :: v)
  | .load8, .i32 a :: v =>
    match Builtin.read8 mem a.toNat with
    | some (b,x) => ⟨.region k labels ls (.i32 x :: v),
        f, .read a.toNat b :: tr⟩
    | none => bad
  | .get x, v => match ls[x]? with
    | some a => put (a :: v)
    | none => bad
  | .set x, a :: v =>
    if x < ls.length then ⟨.region k labels (ls.set x a) v, f, tr⟩ else bad
  | .call x, v => ⟨.invokeHost x k labels ls v, f, tr⟩
  | .brIf d, [.i32 a] =>
    if a = 0 then put [] else ⟨.region (.op (.br d) k) labels ls [], f, tr⟩
  | .br d, [] =>
    match labels, d with
    | l :: rest, 0 => ⟨.region l.target rest ls [], f, tr⟩
    | l :: rest, n+1 => ⟨.region (.op (.br n) l.exit) rest ls [], f, tr⟩
    | [], _ => bad
  | .ret, [.i64 a] => ⟨.escape (some a) (labels.length+1),f,tr⟩
  | _, _ => bad

/-- One administrative step. The host always answers synchronously.
    Returning and trapping propagate through each label and the frame.
    Discard of dormant continuations during propagation is implicit. -/
def reduce (mem : Memory) : Redex → Redex
  | ⟨.region c labels ls vs,f,tr⟩ =>
    match c, labels, vs with
    | .op i k, _, _ => operation mem i k labels ls vs f tr
    | .block b k, _, [] => ⟨.region b (⟨k,k⟩ :: labels) ls [],f,tr⟩
    | .loop b k, _, [] => ⟨.region b (⟨k,.loop b k⟩ :: labels) ls [],f,tr⟩
    | .cond t e k, _, [.i32 a] =>
      ⟨.region (.block (if a = 0 then e else t) k) labels ls [],f,tr⟩
    | .stop, l :: rest, [] => ⟨.region l.exit rest ls [],f,tr⟩
    | _, _, _ => ⟨.unsupported,f,tr⟩
  | ⟨.invokeHost addr k labels ls vs,f,tr⟩ =>
    match addr, vs with
    | 0, .i32 a :: v =>
      if a = 1 then
        match f with
        | 0 => ⟨.escape none (labels.length+1),0,tr⟩
        | n+1 => ⟨.region k labels ls v,n,.debit :: tr⟩
      else ⟨.unsupported,f,tr⟩
    | _, _ => ⟨.unsupported,f,tr⟩
  | ⟨.escape v (n+1),f,tr⟩ => ⟨.escape v n,f,tr⟩
  | ⟨.escape (some a) 0,f,tr⟩ => ⟨.finished (.returned a),f,.returned a :: tr⟩
  | ⟨.escape none 0,f,tr⟩ => ⟨.finished .exhausted,f,tr⟩
  | t => t

def many (mem : Memory) : Nat → Redex → Redex
  | 0, r => r
  | n+1, r => many mem n (reduce mem r)

theorem many_add (mem : Memory) (m n : Nat) (r : Redex) :
    many mem (m+n) r = many mem n (many mem m r) := by
  induction m generalizing r with
  | zero => simp [many]
  | succ m ih => rw [Nat.succ_add, many, many, ih]

end Functional.Wasm.Spec
