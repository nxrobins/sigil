import Expressions.Execution
import Expressions.Render

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Count every literal and operator. The stack discipline forces one
-- more literal than binary operator, regardless of tree shape.
def leaves : Term → Nat
  | .const _ => 1
  | .unary _ t => leaves t
  | .binary _ a b => leaves a + leaves b

def single : Term → Nat
  | .const _ => 0
  | .unary _ t => single t + 1
  | .binary _ a b => single a + single b

theorem shape (t : Term) :
    1 ≤ leaves t ∧
    (source t).length + 1 = 10 * leaves t + single t ∧
    (code t).length + 1 = 2 * leaves t + 2 * single t ∧
    (body (code t)).length + 1 = 12 * leaves t + 3 * single t := by
  induction t with
  | const w => exact ⟨Nat.le_refl _,rfl,rfl,rfl⟩
  | unary op x ih =>
    have src : (Token.one op).bytes.length = 1 := by cases op <;> rfl
    have ops : (emit (.one op)).length = 2 := by cases op <;> rfl
    have bs : (body (emit (.one op))).length = 3 := by cases op <;> rfl
    unfold body at bs
    simp only [source,code,body,Term.tokens,leaves,single,List.flatMap_append,
      List.flatMap_singleton,List.length_append,src,ops,bs] at *
    omega
  | binary op x y a b =>
    have src : (Token.two op).bytes.length = 1 := by cases op <;> rfl
    have ops : (emit (.two op)).length = 1 := by cases op <;> rfl
    have bs : (body (emit (.two op))).length = 1 := by cases op <;> rfl
    unfold body at bs
    simp only [source,code,body,Term.tokens,leaves,single,List.flatMap_append,
      List.flatMap_singleton,List.length_append,src,ops,bs] at *
    omega

def readerFee (t : Term) :=
  1 + 10 * leaves t + 19 * single t + 28 * (leaves t-1) + 9 +
    (Nat.toDigits 10 t.value.toInt.natAbs).length

def writerFee (t : Term) := 1 + 20 * leaves t + single t + (leaves t-1)

theorem maxima {t : Term} (h : (source t).length ≤ bound) :
    (image (code t)).length ≤ 12309 ∧ (code t).length ≤ 8175 ∧
    readerFee t ≤ 77692 ∧ writerFee t ≤ 8596 := by
  have count := shape t
  have width := positions t.value
  unfold bound at h
  rw [image,framed_length,readerFee,writerFee]
  omega

theorem one_page {xs : Bytes} (h : xs.length ≤ bound) :
    1024 + xs.length + (xs.length + 21) ≤ 65536 ∧
    1024 + xs.length + (3*xs.length + 37) ≤ 65536 := by unfold bound at h;omega

theorem full_stack {ts : List Token} {s : List Term} (ok : ts.foldlM build [] = some s) :
    8 * s.length ≤ (ts.flatMap Token.bytes).length := by
  have eq := built ok
  simp only [forest,List.nil_append] at eq
  subst ts
  clear ok
  induction s with
  | nil => exact Nat.le_refl 0
  | cons x s ih =>
    have h : 9 ≤ (x.tokens.flatMap Token.bytes).length := by
      have k := shape x
      unfold source at k
      omega
    rw [forest,List.flatMap_append,List.length_append,List.length_cons]
    omega

end Expressions
