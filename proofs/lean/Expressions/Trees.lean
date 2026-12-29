import Expressions.Source

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def build : List Term → Token → Option (List Term)
  | s,.lit w => some (.const w::s)
  | x::s,.one op => some (.unary op x::s)
  | y::x::s,.two op => some (.binary op x y::s)
  | _,_ => none

def parse (xs : Bytes) : Option Term := do
  let ts ← tokenize xs
  let [t] ← ts.foldlM build [] | none
  return t

theorem tree (t : Term) (s : List Term) : t.tokens.foldlM build s = some (t::s) := by
  induction t generalizing s with
  | const => rfl
  | unary o x ih =>
    rw [Term.tokens,List.foldlM_append,ih]
    rfl
  | binary o x y a b =>
    rw [Term.tokens,List.foldlM_append,List.foldlM_append,a]
    simp [b,build]

def forest : List Term → List Token
  | [] => []
  | t::ts => forest ts ++ t.tokens

theorem grow {s a t} (h : build s a = some t) : forest t = forest s ++ [a] := by
  match s,a with
  | _,.lit w | _::_,.one _ | _::_::_,.two _ =>
    simp only [build,Option.some.injEq] at h
    subst t
    simp [forest,Term.tokens,List.append_assoc]
  | [],.one _ | [],.two _ | [_],.two _ => contradiction

theorem built {ts s t} (h : List.foldlM build s ts = some t) :
    forest t = forest s ++ ts := by
  induction ts generalizing s with
  | nil => change some s = some t at h; cases h; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at h
    cases ha : build s x with
    | none => rw [ha] at h; contradiction
    | some u =>
      rw [ha] at h
      have eq := ih (s := u) h
      rw [eq,grow ha,List.append_assoc]
      rfl

theorem parse_iff (xs : Bytes) (t : Term) : parse xs = some t ↔ source t = xs := by
  constructor
  · unfold parse
    cases lex : tokenize xs with
    | none => intro h; contradiction
    | some ts =>
      cases ok : ts.foldlM build [] with
      | none => simp [ok]
      | some s =>
        match s with
        | [] | _::_::_ => simp [ok]
        | [u] =>
          simp [ok]
          rintro rfl
          have eq : u.tokens = ts := by simpa [forest] using built ok
          exact (tokenized ..).mp (by rw [eq]; exact lex)
  rintro rfl
  have lex : tokenize (source t) = some t.tokens := (tokenized ..).mpr rfl
  simp [parse,lex,tree]

theorem malformed (xs : Bytes) : parse xs = none ↔ ¬WellFormed xs := by
  simp only [WellFormed,←parse_iff]
  cases parse xs <;> simp

theorem unique {x y : Term} (same : source x = source y) : x = y := by
  have := (parse_iff _ _).mpr same
  rw [(parse_iff _ y).mpr rfl] at this
  exact (Option.some.inj this).symm

theorem wellDefined {xs a b} (ha : Answer xs a) (hb : Answer xs b) : a = b := by
  rcases ha with ⟨x,rfl,rfl⟩|⟨badx,rfl⟩ <;> rcases hb with ⟨y,h,rfl⟩|⟨bady,rfl⟩
  · rw [unique h]
  · exact (bady ⟨x,rfl⟩).elim
  · exact (badx ⟨y,h⟩).elim
  rfl

end Expressions
