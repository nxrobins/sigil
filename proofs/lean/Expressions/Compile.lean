import Expressions.Trees
import Expressions.Module

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Emit directly into a reversed buffer. The only state used for
-- validation is stack height. Values are never evaluated by this pass.
structure Cursor where
  height : Nat
  written : Bytes
deriving Repr, DecidableEq

def chunk : Token → Bytes
  | .lit w => 66 :: sleb w
  | .one .neg => [66,127,126]
  | .one .complement => [66,127,133]
  | .two o =>
    let tag := (Token.two o).bytes.headD 0
    [if tag.toNat < 6 then tag+121 else tag+125]

theorem emitted (op : Token) : chunk op = body (emit op) := by
  cases op with
  | lit w => simp [chunk,emit,body,Ins.bytes]
  | one op => cases op <;> decide
  | two op => cases op <;> decide

def advance : Nat → Token → Option Nat
  | h,.lit _ => some (h+1)
  | h+1,.one _ => some (h+1)
  | h+2,.two _ => some (h+1)
  | _,_ => none

def put (c : Cursor) (op : Token) : Option Cursor :=
  (advance c.height op).map fun h => ⟨h,(chunk op).reverse ++ c.written⟩

def assemble (ts : List Token) : Option Bytes := do
  let result ← ts.foldlM put ⟨0,[]⟩
  guard (result.height = 1)
  return frame result.written.reverse

def compile? (xs : Bytes) : Option Bytes := tokenize xs >>= assemble
def compile (xs : Bytes) : Bytes := (compile? xs).getD bad

theorem advance_eq (s : List Term) (op : Token) :
    advance s.length op = (build s op).map List.length := by
  match op,s with
  | .lit _,_ | .one _,[] | .one _,_::_ | .two _,[] | .two _,[_] | .two _,_::_::_ => rfl

theorem generates (ts : List Token) (s : List Term) (z : Bytes) :
    ts.foldlM put ⟨s.length,z⟩ = (ts.foldlM build s).map fun u =>
      Cursor.mk u.length ((body (ts.flatMap emit)).reverse ++ z) := by
  induction ts generalizing s z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,put]
    simp only [advance_eq]
    cases build s x with
    | none => rfl
    | some u =>
      change xs.foldlM put ⟨u.length,(chunk x).reverse ++ z⟩ =
        (xs.foldlM build u).map _
      rw [ih,emitted]
      simp [body,List.append_assoc]

theorem compilation (xs : Bytes) :
    compile? xs = (parse xs).map fun t => image (code t) := by
  unfold compile? parse
  cases tokenize xs with
  | none => rfl
  | some ts =>
    have gen := generates ts [] []
    simp only [List.length_nil,List.append_nil] at gen
    simp only [Option.bind_eq_bind,Option.bind_some,assemble,gen]
    cases hs : ts.foldlM build [] with
    | none => rfl
    | some s =>
      match s with
      | [] | _::_::_ => simp [guard,failure]
      | [t] =>
        have forms : t.tokens = ts := by simpa [forest] using built hs
        subst ts
        simp [guard,image,code]

theorem compiled (xs raw : Bytes) :
    compile? xs = some raw ↔ ∃ t, source t = xs ∧ image (code t) = raw := by
  rw [compilation,Option.map_eq_some_iff]
  simp only [parse_iff]

theorem rejected (xs : Bytes) : compile? xs = none ↔ ¬WellFormed xs := by
  rw [compilation,Option.map_eq_none_iff,malformed]

end Expressions
