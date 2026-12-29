import Expressions.Trees

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- The evaluator operates on words, with no expression stack.
def evalOp : List Word → Token → Option (List Word)
  | s,.lit w => some (w::s)
  | x::s,.one .neg => some ((0-x)::s)
  | x::s,.one .complement => some ((-1-x)::s)
  | y::x::s,.two .add => some ((x+y)::s)
  | y::x::s,.two .sub => some ((x-y)::s)
  | y::x::s,.two .mul => some ((x*y)::s)
  | y::x::s,.two .band => some ((x &&& y)::s)
  | y::x::s,.two .bor => some ((x ||| y)::s)
  | y::x::s,.two .xor => some (((x ||| y) - (x &&& y))::s)
  | _,_ => none

theorem complement (x : Word) : -1 - x = ~~~x := by
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add x]
  rw [BitVec.add_comm (~~~x),←BitVec.add_assoc]
  simp

theorem symmetric_difference (x y : Word) :
    (x ||| y) - (x &&& y) = x ^^^ y := by
  have disjoint : (x ^^^ y) &&& (x &&& y) = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and,BitVec.getElem_xor,BitVec.getElem_zero]
    cases x[i] <;> cases y[i] <;> rfl
  have union : (x ||| y) = (x ^^^ y) ||| (x &&& y) := by
    ext i hi
    simp only [BitVec.getElem_and,BitVec.getElem_xor,BitVec.getElem_or]
    cases x[i] <;> cases y[i] <;> rfl
  rw [union,←BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
  exact BitVec.add_sub_cancel ..

theorem calc_step (s : List Term) (a : Token) :
    evalOp (s.map Term.value) a = (build s a).map (List.map Term.value) := by
  match a,s with
  | .lit _,_ => rfl
  | .one op,[] => cases op <;> rfl
  | .two op,[] | .two op,[_] => cases op <;> rfl
  | .one op,x::xs =>
    have h : (match op with | .neg => 0 - x.value | .complement => -1 - x.value) =
        op.apply x.value := by
      cases op
      · exact BitVec.zero_sub _
      · exact complement _
    cases op <;> exact congrArg (fun v => some (v :: xs.map Term.value)) h
  | .two op,y::x::xs =>
    cases op <;> try rfl
    exact congrArg (fun v => some (v :: xs.map Term.value))
      (symmetric_difference x.value y.value)

theorem calc_stack (s : List Term) (ts : List Token) :
    ts.foldlM evalOp (s.map Term.value) =
      (ts.foldlM build s).map (List.map Term.value) := by
  induction ts generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,calc_step]
    cases build s x with
    | none => rfl
    | some u => exact ih u

def evaluate (xs : Bytes) : Option Word := do
  let ts ← tokenize xs
  let [x] ← ts.foldlM evalOp [] | none
  return x

def interpret (xs : Bytes) : Bytes := ((evaluate xs).map line).getD bad

theorem evaluates (xs : Bytes) : evaluate xs = (parse xs).map Term.value := by
  unfold evaluate parse
  cases tokenize xs with
  | none => rfl
  | some ts =>
    have eq := calc_stack [] ts
    simp only [List.map_nil] at eq
    simp only [Option.bind_some,Option.bind_eq_bind,eq]
    cases ts.foldlM build [] with
    | none => rfl
    | some s => match s with | [] | [_] | _::_::_ => rfl

theorem interprets (xs ys : Bytes) : interpret xs = ys ↔ Answer xs ys := by
  suffices h : Answer xs (interpret xs) from
    ⟨by rintro rfl; exact h,fun h' => wellDefined h h'⟩
  rw [interpret,evaluates]
  cases eq : parse xs with
  | none => exact .inr ⟨(malformed _).mp eq,rfl⟩
  | some t => exact .inl ⟨t,(parse_iff ..).mp eq,rfl⟩

end Expressions
