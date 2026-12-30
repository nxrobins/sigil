import StreamDisclosure.Access
namespace StreamDisclosure.Files
open StreamCursor StreamLine StreamBudget StreamController

/-- Private monitor. Its success bit stays inside the coordinator. Only
    fresh runs with a faithful, independently bound provider can be compared. -/
def check (f : Binding) (i : Image) (e : Engine) (row : List Nat)
    (obs : List (Option (Nat × Use))) : Bool :=
  match capture i e row with
  | none => false
  | some claim => matchesFiles f claim.trace.events obs

variable {f : Binding} {i : Image} {e : Engine} {row : List Nat}
  {obs : List (Option (Nat × Use))}

theorem trusted : check f i e row obs = true ↔
    checked i = true ∧ f.input ≠ f.output ∧
      ∃ p b xs cs, Words.parse row = some (p,b,xs,cs) ∧
        obs = records f {} (session i e p b xs cs).events := by
  cases h : Words.parse row with
  | none => simp [check,capture,h,guard,failure]
  | some t =>
    obtain ⟨p,b,xs,cs⟩ := t
    by_cases v : checked i = true
    · simp [check,capture,h,guard,v,matchesFiles,and_assoc]
    simp [check,capture,h,guard,v,failure]

theorem checked_at (h : check f i e row obs = true) :
    ∃ p b xs cs, Words.parse row = some (p,b,xs,cs) ∧
    ∀ pre n op bs post, (session i e p b xs cs).events = pre ++ .commit n op bs :: post →
      f.input ≠ f.output ∧ Permitted p (view pre) op ∧ Transfer op bs ∧
      Ordered (cursor pre) (.commit n op bs) ∧
      Physical ((ports pre).memory xs) (.commit n op bs) ∧
      obs[pre.length]? = some (some (n,effect f (view pre) op bs)) := by
  obtain ⟨v,pair,p,b,xs,cs,parsed,rfl⟩ := trusted.mp h
  obtain ⟨rep,word,_⟩ := decoded parsed
  exact ⟨p,b,xs,cs,parsed,fun _ _ _ _ _ split =>
    at_use v rep word (exact.mpr ⟨pair,rfl⟩) split⟩

theorem no_io {p b xs cs} (h : check f i e row obs = true)
    (parsed : Words.parse row = some (p,b,xs,cs)) (no : ¬Granted p) : obs = [] := by
  obtain ⟨_,_,q,c,source,pulses,other,rfl⟩ := trusted.mp h
  rw [parsed] at other
  cases other
  rw [no_effect (decoded parsed).1 no]
  rfl

end StreamDisclosure.Files
