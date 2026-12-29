import ReadDisclosure.Witnesses

namespace ReadDisclosure
open CsvRead ReadRuntime ReadProvider

/-- A compatibility question about this entire profile. This record has
    no authority. Missing decisions cannot support a positive answer. -/
inductive Decision where
  | pending | allow | forbid
  deriving DecidableEq, Repr

structure Policy where
  resolveBeforeGrant : Decision := .pending
  distinguishDenial : Decision := .pending
  revealSize : Decision := .pending
  logDenial : Decision := .pending
  deriving DecidableEq, Repr

def compatible (p : Program) (policy : Policy) (traceBuild : Bool) :=
  accepts p && policy.resolveBeforeGrant == .allow &&
    policy.distinguishDenial == .allow && policy.revealSize == .allow &&
    (!traceBuild || policy.logDenial == .allow)

/-- Four necessary permissions stated over behaviors, with the same
    public request and budget in each comparison. An enabled build may
    have a subscriber tomorrow even if today's subscriber filters events. -/
structure Covers (p : Program) (q : Policy) (trace : Bool) : Prop where
  subject : accepts p = true
  lookup : ∀ i v, Valid p i v → Blocked i → ∀ name,
    CsvRead.Event.canonicalize name ∈ visible (i.exit v).journal → q.resolveBeforeGrant = .allow
  metadata : ∀ i v j w m, Valid p i v → Valid p j w →
    i.request = j.request → i.budget = j.budget → Blocked i →
    (∃ name, j.evidence = .missing name) →
    check p i m ≠ check p j m → q.distinguishDenial = .allow
  charge : ∀ (i j : Input) m line a b, i.request = j.request → i.budget = j.budget →
    check p i m = some ⟨.ok line a,[]⟩ → check p j m = some ⟨.ok line b,[]⟩ →
    a ≠ b → q.revealSize = .allow
  diagnostic : ∀ i (x : Filter) out, x.compiled = trace →
    check p i x.mode = some out → out.events ≠ [] → q.logDenial = .allow

theorem permissions (p q t) : compatible p q t = true ↔ Covers p q t := by
  simp only [compatible,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨pass,resolve⟩,dist⟩,size⟩,flag⟩
    refine ⟨pass,fun _ _ _ _ _ _ => resolve,fun _ _ _ _ _ _ _ _ _ _ _ _ => dist,
      fun _ _ _ _ _ _ _ _ _ _ _ => size,?_⟩
    intro i x out built actual nonempty
    obtain ⟨v,_,rfl⟩ := checked.mp actual
    have enabled := ((visible_iff ..).mp nonempty).1
    exact flag.resolve_left (fun off => by simp [Filter.mode,built,off] at enabled)
  · intro cov
    have pass := cov.subject
    have hit := Samples.refused_ok pass
    have missing := Samples.missing_ok pass
    have denied : Blocked Samples.refused := ⟨"a/b",_,rfl⟩
    obtain ⟨same,paid,_,_,diff⟩ := Samples.resolution pass .disabled
    obtain ⟨r,b,x,y⟩ := Samples.length pass .disabled
    refine ⟨⟨⟨⟨pass,cov.lookup _ _ hit denied _ (Samples.before_grant pass).1⟩,
      cov.metadata _ _ _ _ _ hit missing same paid denied ⟨"a/b",rfl⟩ diff⟩,
      cov.charge _ _ _ _ _ _ r b x y (by decide)⟩,?_⟩
    cases t
    · exact .inl rfl
    · exact .inr (cov.diagnostic Samples.refused ⟨true,true,true,true,true⟩ _
        rfl (Samples.resolution pass .enabled).2.2.1 (by decide))

theorem pending (p t) : compatible p {} t = false := by simp [compatible]

theorem no_silent_opt_in {p} {q : Policy} (missing : q.logDenial ≠ .allow) :
    compatible p q true = false := by simp [compatible,missing]

end ReadDisclosure
