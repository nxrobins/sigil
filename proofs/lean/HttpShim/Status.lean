import HttpHost.Contract

namespace HttpShim.Secret
open HttpHost

/-- Preserve exactly the two classifications used while scanning original text. -/
def SameStatus (s t : Secrets) : Prop :=
  ∀ name, (first name s).isSome = (first name t).isSome ∧
    ((first name s).bind utf).isSome = ((first name t).bind utf).isSome

def skeleton : Decision Expansion → Decision (List String)
  | .deny e => .deny e
  | .pass out => .pass (out.uses.map Prod.fst)

theorem scan_status {s t} (same : SameStatus s t) (n acc acc' key input) :
    skeleton (scan s n acc key input) = skeleton (scan t n acc' key input) := by
  induction n generalizing acc acc' key input with
  | zero => rfl
  | succ n ih =>
    simp only [scan]
    split
    · split <;> rfl
    split
    · split <;> exact ih ..
    split
    · rename_i k _ _ tail
      have eq := same (String.ofList k.reverse)
      cases es : first (String.ofList k.reverse) s <;>
        cases et : first (String.ofList k.reverse) t <;> simp [es,et] at eq ⊢
      rename_i left right
      cases el : utf left <;> cases er : utf right <;> simp [el,er] at eq ⊢
      rename_i v w
      have inductionResult := ih (v.toList.reverse ++ acc) (w.toList.reverse ++ acc') none tail
      split <;> split <;> simp_all [skeleton]
    · exact ih ..

theorem expand_status {s t} (same : SameStatus s t) (blob) :
    skeleton (expand s blob) = skeleton (expand t blob) :=
  scan_status same _ _ _ _ _

theorem expand_negative {s t blob e} (same : SameStatus s t)
    (deny : expand s blob = .deny e) : expand t blob = .deny e := by
  have eq := expand_status same blob
  rw [deny] at eq
  cases h : expand t blob <;> simp_all [skeleton]

theorem expand_names {s t blob out} (same : SameStatus s t)
    (done : expand s blob = .pass out) :
    ∃ out', expand t blob = .pass out' ∧ out.uses.map Prod.fst = out'.uses.map Prod.fst ∧
      ∀ item ∈ out'.uses, Granted t item := by
  have eq := expand_status same blob
  rw [done] at eq
  cases h : expand t blob with
  | deny e => simp [h,skeleton] at eq
  | pass out' => exact ⟨_,rfl,by simpa [h,skeleton] using eq,scan_granted h⟩

/-- Equal status forces rejection before field parsing in both executions in
    the substitution-failure case. No peer or scheduling agreement needed. -/
theorem abort_status {p net s t i u b x a raw text e}
    (same : SameStatus s t)
    (auth : destination p net ⟨i,u,.fields b x true⟩ = .pass a)
    (copied : FileWrite.copy i.memory FileWrite.bodyCap b = .ok raw)
    (size : 0 ≤ x.len.toInt ∧ x.len.toInt ≤ 8192)
    (fields : readText i.memory 8192 x = .pass text)
    (deny : expand s text = .deny e) (v w sch sch' r r') :
    serve p ⟨net,s⟩ ⟨i,u,.fields b x true⟩ v sch r = reject i e ∧
    serve p ⟨net,t⟩ ⟨i,u,.fields b x true⟩ w sch' r' = reject i e := by
  have small : ¬(x.len.toInt < 0 ∨ 8192 < x.len.toInt) := by omega
  simp [serve,prepare,auth,payload,copied,readFields,if_neg small,fields,
    parseBlob,deny,expand_negative same deny]

end HttpShim.Secret
