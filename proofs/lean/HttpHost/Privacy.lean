import HttpHost.Service

namespace HttpHost
open KeyValue (Input Resource Bytes)

/-- Project only the facts about the fields that affect local control.
    Invalid substitution, invalid fields and empty fields are distinct. -/
def shape (x : Decision Fields) : Decision Bool :=
  match x with
  | .deny e => .deny e
  | .pass fs => .pass fs.isEmpty

/-- Header values and other private state may differ. Transport observations
    must agree on corresponding initial attempts. A field-bearing request
    cannot continue to any redirect target. -/
def SameResponse (v : Peer) :=
  ∀ u m body fs gs, fs ≠ [] → gs ≠ [] →
    v 0 ⟨u,m,body,fs⟩ = v 0 ⟨u,m,body,gs⟩

theorem field_step {p g u m body fs gs} (a : fs ≠ []) (b : gs ≠ []) (y) :
    step p g ⟨u,m,body,fs⟩ y = step p g ⟨u,m,body,gs⟩ y := by
  cases y with
  | response s l r => cases l <;> simp [step,redirect,a,b]
  | _ => rfl

theorem worker_view {p g u m body fs gs v} (a : fs ≠ []) (b : gs ≠ [])
    (equal : SameResponse v) (t) :
    watch t (run p g v 6 0 ⟨u,m,body,fs⟩) =
    watch t (run p g v 6 0 ⟨u,m,body,gs⟩) := by
  rw [run,run,equal u m body fs gs a b,field_step a b]
  split <;> rfl

theorem settle_view {i r t w w'} (eq : watch t w = watch t w') :
    (settle i r t w).visible = (settle i r t w').visible := by
  unfold settle
  rw [eq]
  split <;> rfl

theorem coupled {p g s₁ s₂ i u b x v sch r}
    (same : shape (readFields i.memory x s₁ true) = shape (readFields i.memory x s₂ true))
    (peer : SameResponse v) :
    (serve p ⟨g,s₁⟩ ⟨i,u,.fields b x true⟩ v sch r).visible =
    (serve p ⟨g,s₂⟩ ⟨i,u,.fields b x true⟩ v sch r).visible := by
  simp only [serve,prepare,payload]
  cases destination p g ⟨i,u,.fields b x true⟩
  · rfl
  · cases FileWrite.copy i.memory FileWrite.bodyCap b
    · rfl
    · cases ea : readFields i.memory x s₁ true <;>
        cases eb : readFields i.memory x s₂ true <;> simp [ea,eb,shape] at same
      · rw [same]
      · rename_i f g'
        by_cases empty : f = []
        · simp [empty] at same
          rw [empty,same]
        · have other : g' ≠ [] := by
            intro h
            simp [h,empty] at same
          dsimp only
          split
          · exact settle_view (worker_view empty other peer _)
          · rfl

/-- These shim sites have no explicit typed trace hooks. At the fixed
    guest boundary a negative packed result produces only a numeric trap. -/
def diagnostic (x : View) : Option String :=
  if x.code < 0 then some ("tool returned error (" ++ toString (-x.code) ++ ")") else none

theorem diagnostics {a b : View} (eq : a.code = b.code) :
    diagnostic a = diagnostic b := by simp [diagnostic,eq]

end HttpHost
