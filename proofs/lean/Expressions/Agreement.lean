import Expressions.Limits

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- A decoder for the exact instruction language used by the compiler.
-- A long immediate for -1 is distinct from the short unary marker.
def invert : Code → Option (List Token)
  | [] => some []
  | .imm w :: tail => (invert tail).map (.lit w :: ·)
  | .minus :: .mul :: tail => (invert tail).map (.one .neg :: ·)
  | .minus :: .xor :: tail => (invert tail).map (.one .complement :: ·)
  | .minus :: _ => none
  | .add :: tail => (invert tail).map (.two .add :: ·)
  | .sub :: tail => (invert tail).map (.two .sub :: ·)
  | .mul :: tail => (invert tail).map (.two .mul :: ·)
  | .band :: tail => (invert tail).map (.two .band :: ·)
  | .bor :: tail => (invert tail).map (.two .bor :: ·)
  | .xor :: tail => (invert tail).map (.two .xor :: ·)

theorem inverse (ts : List Token) :
    invert (ts.flatMap emit) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h : invert (emit t ++ ts.flatMap emit) =
        (invert (ts.flatMap emit)).map (t :: ·) := by
      cases t with
      | lit => rfl
      | one o => cases o <;> rfl
      | two o => cases o <;> rfl
    rw [List.flatMap_cons,h,ih]; rfl

def recover (raw : Bytes) : Option Bytes := do
  let ops ← load raw
  let ts ← invert ops
  return ts.flatMap Token.bytes

theorem recover_source {t} (h : (source t).length ≤ bound) :
    recover (image (code t)) = some (source t) := by
  rw [recover,loaded h]
  simp [code,inverse,source]

def validatesPair (xs raw : Bytes) : Bool :=
  decide (xs.length ≤ bound ∧ compile? xs = some raw)

theorem validates_iff (xs raw : Bytes) :
    validatesPair xs raw = true ↔ xs.length ≤ bound ∧
    ∃ t, source t = xs ∧ image (code t) = raw := by
  simp only [validatesPair,decide_eq_true_eq,compiled]

theorem certificate {xs raw} (ok : validatesPair xs raw = true) :
    recover raw = some xs ∧ compile xs = raw ∧
    ∃ w, invoke raw = some w ∧ evaluate xs = some w ∧ interpret xs = line w ∧
      render w = some (line w) ∧ 2 ≤ (line w).length ∧ (line w).length ≤ 21 := by
  obtain ⟨small,t,rfl,rfl⟩ := (validates_iff ..).mp ok
  have parsed := (parse_iff _ t).mpr rfl
  refine ⟨recover_source small,?_,t.value,returns small,?_,?_,rendered _,length_line _⟩
  · simp [compile,compilation,parsed]
  · simp [evaluates,parsed]
  simp [interpret,evaluates,parsed]

theorem stale {xs raw} (ok : validatesPair xs raw = true) {ys other}
    (new : validatesPair ys other = true) : xs = ys ↔ raw = other := by
  obtain ⟨a,b,_⟩ := certificate ok
  obtain ⟨c,d,_⟩ := certificate new
  constructor
  · rintro rfl; exact b.symm.trans d
  rintro rfl
  exact Option.some.inj (a.symm.trans c)

theorem malformed_outputs {xs} (badInput : ¬WellFormed xs) :
    interpret xs = bad ∧ compile xs = bad ∧
    (∀ raw, validatesPair xs raw = false) ∧ invoke (compile xs) = none := by
  have fail := (rejected _).mpr badInput
  have x := (interprets xs bad).mpr (.inr ⟨badInput,rfl⟩)
  simp [x,compile,fail,validatesPair,no_module]

theorem total {xs : Bytes} (small : xs.length ≤ bound) :
    (¬WellFormed xs ∧ interpret xs = bad ∧ compile xs = bad ∧ invoke (compile xs) = none) ∨
    ∃ t, source t = xs ∧ interpret xs = line t.value ∧
      compile xs = image (code t) ∧ validatesPair xs (compile xs) = true ∧
      invoke (compile xs) = some t.value ∧ (compile xs).length ≤ 12309 ∧
      (code t).length ≤ 8175 ∧
      ∀ a b s, code t = a ++ b → ∃ u, run a s = some u ∧ run b u = some (t.value::s) := by
  by_cases ok : WellFormed xs
  · obtain ⟨t,rfl⟩ := ok
    have c : compile (source t) = image (code t) := by
      simp [compile,compilation,(parse_iff _ t).mpr rfl]
    obtain ⟨len,ops,_⟩ := maxima small
    refine .inr ⟨t,rfl,(interprets ..).mpr (.inl ⟨t,rfl,rfl⟩),c,
      (validates_iff ..).mpr ⟨small,t,rfl,c.symm⟩,by rw [c]; exact returns small,
      by rw [c];exact len,ops,fun _ _ s cut => prefix_safe cut s⟩
  obtain ⟨i,c,_,n⟩ := malformed_outputs ok
  exact .inl ⟨ok,i,c,n⟩

end Expressions
