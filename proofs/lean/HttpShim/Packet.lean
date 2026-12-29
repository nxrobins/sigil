import HttpShim.Contract

namespace HttpShim.Packet
open HttpHost HttpShim

/-- A successful header pass determines the exact loop count, including
    the empty-fields case and duplicate names. -/
theorem loop_count {m x secrets sec fs}
    (ok : (headers m x secrets sec).2 = .pass fs) :
    (headers m x secrets sec).1 = .loop sec fs.length true := by
  unfold headers at ok ⊢
  (repeat' split at ok) <;> try contradiction
  all_goals
    simp only [collect,Rows.decision] at ok ⊢
    split at ok <;> simp_all <;> rw [if_neg (by omega)]

def expected (d : Data) (fs : Fields) : Stop :=
  match d with
  | .fields _ _ sec => .loop sec fs.length true
  | _ => .bare

theorem shape_of_pass {p g c q}
    (ready : prepare p g c = .pass q) : (plan p g c).1 = expected c.data q.fields := by
  rw [← agrees] at ready
  unfold plan at ready ⊢
  (repeat' split at ready) <;> try contradiction
  unfold load at ready ⊢
  (repeat' split at ready) <;> try contradiction
  · simp_all [expected]
  · simp_all [expected]
  simp only [submit] at ready
  (repeat' split at ready) <;> try contradiction
  rename_i fs ok
  cases ready
  have h := loop_count ok
  simp_all [expected]

theorem invariant {p net s t c}
    (identical : plan p ⟨net,s⟩ c = plan p ⟨net,t⟩ c)
    (pkg v r fmt h outer inner) :
    verify pkg p ⟨net,s⟩ c v r fmt h outer inner =
    verify pkg p ⟨net,t⟩ c v r fmt h outer inner := by
  have prep : prepare p ⟨net,s⟩ c = prepare p ⟨net,t⟩ c := by
    rw [← agrees,← agrees,identical]
  have same (a abort) :
      HttpBody.verify pkg.parent p ⟨net,s⟩ c v r a abort fmt =
      HttpBody.verify pkg.parent p ⟨net,t⟩ c v r a abort fmt := by
    funext xs vs ws rs
    simp only [HttpBody.verify,HttpExchange.certify,HttpExchange.inspect,
      HttpWatch.inspect,HttpWatch.subject,prep]
    rfl
  simp only [verify,dispatch,route,path,serve,identical,prep,same]

/-- For identical successful requests the private packet need not change,
    regardless of which history or slot outcome is being checked. -/
theorem same_request {p net s t c q}
    (left : prepare p ⟨net,s⟩ c = .pass q)
    (right : prepare p ⟨net,t⟩ c = .pass q)
    (pkg v r fmt h outer inner) :
    verify pkg p ⟨net,s⟩ c v r fmt h outer inner =
    verify pkg p ⟨net,t⟩ c v r fmt h outer inner := by
  apply invariant
  apply Prod.ext
  · rw [shape_of_pass left,shape_of_pass right]
  · rw [agrees,agrees,left,right]

theorem used_names {p net s i url b x q}
    (ready : prepare p ⟨net,s⟩ ⟨i,url,.fields b x true⟩ = .pass q) :
    ∃ text, ∃ out : Expansion, readText i.memory 8192 x = .pass text ∧
      expand s text = .pass out ∧ (∀ item ∈ out.uses, Granted s item) ∧
      (∀ t, (∀ item ∈ out.uses, Granted t item) → ∀ pkg v r fmt h outer inner,
      verify pkg p ⟨net,s⟩ ⟨i,url,.fields b x true⟩ v r fmt h outer inner =
      verify pkg p ⟨net,t⟩ ⟨i,url,.fields b x true⟩ v r fmt h outer inner) := by
  obtain ⟨text,out,blob,done,grants,preserved⟩ := Secret.stable_names ready
  exact ⟨text,out,blob,done,grants,fun t es => same_request ready (preserved t es)⟩

theorem later_grants {p net s c q}
    (ready : prepare p ⟨net,s⟩ c = .pass q) (t pkg v r fmt h outer inner) :
    verify pkg p ⟨net,s⟩ c v r fmt h outer inner =
    verify pkg p ⟨net,s ++ t⟩ c v r fmt h outer inner :=
  same_request ready (Secret.stable_request ready t) ..

/-- An earlier destination refusal makes all secret lists interchangeable,
    including ones with different names, encodings and lengths. -/
theorem unreachable {p net c code}
    (deny : destination p net c = .deny code) (s t pkg v r fmt h outer inner) :
    verify pkg p ⟨net,s⟩ c v r fmt h outer inner =
    verify pkg p ⟨net,t⟩ c v r fmt h outer inner := by
  apply invariant
  unfold destination at deny
  unfold plan
  (repeat' split at deny) <;> simp_all

/-- Plain and headerless calls can change the whole store without changing
    private acceptance or returned bytes for the fixed observations. -/
theorem plain {c : Call}
    (mode : ∀ b x, c.data ≠ .fields b x true) (p net s t pkg v r fmt h outer inner) :
    verify pkg p ⟨net,s⟩ c v r fmt h outer inner =
    verify pkg p ⟨net,t⟩ c v r fmt h outer inner := by
  apply invariant
  simp only [plan]
  (repeat' split) <;> try rfl
  cases hd : c.data with
  | fields b x sec =>
    cases sec
    · simp [load,headers]
    · exact False.elim (mode b x hd)
  | _ => rfl

end HttpShim.Packet
