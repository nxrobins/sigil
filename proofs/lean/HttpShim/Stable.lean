import HttpHost.Contract

namespace HttpShim.Secret
open HttpHost

/-- Appending later entries is immaterial to an earlier match, even for the same name. -/
theorem append_first {name entries raw} (found : first name entries = some raw)
    (suffix : Secrets) : first name (entries ++ suffix) = some raw := by
  induction entries with
  | nil => contradiction
  | cons entry entries ih =>
    rcases entry with ⟨key, value⟩
    by_cases h : key = name
    · simpa [first,h] using found
    · simpa [first,h] using ih (by simpa [first,h] using found)

theorem scan_stable {s n acc key input out}
    (run : scan s n acc key input = .pass out)
    {t} (agree : ∀ item ∈ out.uses, Granted t item) :
    scan t n acc key input = .pass out := by
  induction n generalizing acc key input out with
  | zero => contradiction
  | succ n ih =>
    simp only [scan] at run ⊢
    (repeat' split at run) <;> first
      | contradiction
      | rfl
      | exact ih run agree
      | (cases run; rfl)
      | (rename_i recursive; cases run
         simp only [List.mem_cons] at agree
         obtain ⟨bytes, found, text⟩ := agree _ (.inl rfl)
         rw [found]
         simp only [text, ih recursive (fun item used => agree item (.inr used))])

theorem expand_stable {s blob out} (run : expand s blob = .pass out)
    {t} (agree : ∀ item ∈ out.uses, Granted t item) : expand t blob = .pass out :=
  scan_stable run agree

theorem stable_suffix {s blob out} (run : expand s blob = .pass out)
    (extra : Secrets) : expand (s ++ extra) blob = .pass out := by
  refine expand_stable run ?_
  intro item used
  obtain ⟨bytes, found,eq⟩ := scan_granted run item used
  exact ⟨bytes, append_first found _,eq⟩

theorem stable_names {p net secrets i u b x q}
    (ready : prepare p ⟨net,secrets⟩ ⟨i,u,.fields b x true⟩ = .pass q) :
    ∃ text, ∃ out : Expansion, readText i.memory 8192 x = .pass text ∧
      expand secrets text = .pass out ∧ (∀ item ∈ out.uses, Granted secrets item) ∧
      (∀ t, (∀ item ∈ out.uses, Granted t item) →
      prepare p ⟨net,t⟩ ⟨i,u,.fields b x true⟩ = .pass q) := by
  obtain ⟨dest,m,pl⟩ := prepared.mp ready
  simp only [payload,readFields,parseBlob,if_true] at pl
  (repeat' split at pl) <;> try contradiction
  rename_i bytes body _ fs fields
  (repeat' split at fields) <;> try contradiction
  rename_i small _ text read _ out ok
  refine ⟨text,out,read,ok,scan_granted ok,fun t agree => prepared.mpr ⟨dest,m,?_⟩⟩
  simp only [payload,body,readFields,if_neg small,read,parseBlob,if_true,
    expand_stable ok agree,fields,pl]

theorem stable_fields {mem x s fs} (run : readFields mem x s true = .pass fs)
    (extra : Secrets) : readFields mem x (s ++ extra) true = .pass fs := by
  simp only [readFields,parseBlob,if_true] at run ⊢
  (repeat' split at run) <;> try contradiction
  rename_i out ok
  rename_i h _ _ _ _
  simp only [if_neg h,stable_suffix ok extra,run]

theorem stable_request {p net secrets c q} (ready : prepare p ⟨net,secrets⟩ c = .pass q)
    (extra : Secrets) : prepare p ⟨net,secrets ++ extra⟩ c = .pass q := by
  obtain ⟨dest,m,pl⟩ := prepared.mp ready
  refine prepared.mpr ⟨dest,m,?_⟩
  cases data : c.data with
  | get => rw [data] at pl; exact pl
  | post b => rw [data] at pl; exact pl
  | fields b x sub =>
    rw [data] at pl
    cases sub
    · exact pl
    simp only [payload] at pl ⊢
    (repeat' split at pl) <;> try contradiction
    rename_i fs ok
    rw [stable_fields ok extra]
    exact pl

theorem stable_receipt {p net secrets c q} (ready : prepare p ⟨net,secrets⟩ c = .pass q)
    (extra : Secrets) (peer sched resource) :
    serve p ⟨net,secrets⟩ c peer sched resource =
    serve p ⟨net,secrets ++ extra⟩ c peer sched resource := by
  simp only [serve,ready,stable_request ready extra]

end HttpShim.Secret
