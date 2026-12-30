import HostSources.Clock
import HostSources.Draw

namespace HostSources
open KeyValue (Input Resource output pack Enough Space)

theorem small {a : Int32} (ok : Allowed a) : a.toInt.toNat ≤ KeyValue.valueCap := by
  unfold Allowed cap at ok
  unfold KeyValue.valueCap FileWrite.bodyCap
  omega

/-- Exactly which prefixes can be observed, including stops after entropy
    consumption or before a guest reply. The service may still settle. -/
inductive Permitted (g : Generator) (i : Input) (s : Service) (a : Int32)
    (j : List Action) : Prop where
  | refused (no : g = .denied) (h : j <+: [.enter false,.reply (-403)])
  | bad (yes : g ≠ .denied) (bad : ¬Allowed a)
      (h : j <+: [.enter true,.reply (-400)])
  | deterministic (x : UInt64) (mode : g = .fixed x) (ok : Allowed a)
      (h : j <+: .enter true :: .words (count a.toInt.toNat) ::
        (deliver (progress g a) i s.resource (seeded x a.toInt.toNat)).log)
  | external (xs : Bytes) (mode : g = .live) (ok : Allowed a)
      (src : s.entropy = .data xs) (len : xs.length = a.toInt.toNat)
      (h : j <+: .enter true :: .request xs.length :: .received xs.length ::
        (deliver g i s.resource xs).log)
  | fault (k : Nat) (mode : g = .live) (ok : Allowed a)
      (failed : s.entropy = .error k ∨
        ∃ xs, s.entropy = .data xs ∧ xs.length = k ∧ k ≠ a.toInt.toNat)
      (h : j <+: [.enter true,.request a.toInt.toNat,.failed (min k a.toInt.toNat),.reply (-500)])

theorem incomplete {a s xs} (ok : Allowed a) (src : s.entropy = .data xs)
    (short : xs.length ≠ a.toInt.toNat) (i) :
    let n := a.toInt.toNat
    draw .live i s a =
      ⟨[.enter true,.request n,.failed (min xs.length n),.reply (-500)],i,.live,-500⟩ := by
  rw [granted (by simp) ok,fetch,src]
  simp only [if_neg short]; rfl

theorem every_cut {g i s a j} (h : j <+: (draw g i s a).log) : Permitted g i s a j := by
  by_cases d : g = .denied
  · subst g; rw [denied] at h; exact .refused rfl h
  by_cases ok : Allowed a
  · cases g with
    | denied => contradiction
    | fixed x =>
      rw [fixed ok] at h
      refine .deterministic x rfl ok ?_
      rw [progress,if_pos (show 0 < a.toInt ∧ a.toInt ≤ cap from ok)]
      exact h
    | live =>
      cases e : s.entropy with
      | error k => rw [entropy_error ok e] at h; exact .fault k rfl ok (.inl e) h
      | data xs =>
        by_cases eq : xs.length = a.toInt.toNat
        · rw [secure ok e eq] at h; exact .external xs rfl ok e eq h
        · rw [incomplete ok e eq] at h
          exact .fault xs.length rfl ok (.inr ⟨_,e,rfl,eq⟩) h
  · rw [invalid d ok] at h; exact .bad d ok h

theorem extendible {g i s a j} (h : Permitted g i s a j) : j <+: (draw g i s a).log := by
  cases h with
  | refused d cut => subst g; rw [denied]; exact cut
  | bad yes bad cut => rw [invalid yes bad]; exact cut
  | deterministic x eq ok cut =>
    subst g
    rw [progress,if_pos (show 0 < a.toInt ∧ a.toInt ≤ cap from ok)] at cut
    rw [fixed ok]; exact cut
  | external xs eq ok e len cut => subst g; rw [secure ok e len]; exact cut
  | fault k eq ok failed cut =>
    subst g
    rcases failed with src | ⟨xs,src,rfl,ne⟩
    · rw [entropy_error ok src]; exact cut
    · rw [incomplete ok src ne]; exact cut

theorem no_provider {g i s a j} (h : Permitted g i s a j)
    (denial : g = .denied ∨ ¬Allowed a) :
    (draw g i s a).after = i ∧ (draw g i s a).next = g ∧
    ∀ e ∈ j, (∃ b, e = .enter b) ∨ (∃ z, e = .reply z) := by
  have part := extendible h
  by_cases d : g = .denied
  · subst g
    rw [denied] at part ⊢
    refine ⟨rfl,rfl,fun e mem => ?_⟩
    have := part.subset mem
    simp at this
    rcases this with rfl|rfl <;> simp
  · rw [invalid d (denial.resolve_left d)] at part ⊢
    refine ⟨rfl,rfl,fun e mem => ?_⟩
    have := part.subset mem
    simp at this
    rcases this with rfl|rfl <;> simp

theorem local_only (g i r xs) (n) :
    Action.request n ∉ (deliver g i r xs).log ∧ Action.words n ∉ (deliver g i r xs).log := by
  rw [deliver]
  split
  · simp only [stages]; split <;> simp <;> split <;> simp
  · simp [record,failure]

theorem authority {g i s a j n} (h : Permitted g i s a j) :
    (Action.request n ∈ j → g = .live ∧ Allowed a ∧ n = a.toInt.toNat) ∧
    (Action.words n ∈ j → (∃ x, g = .fixed x) ∧ Allowed a ∧ n = count a.toInt.toNat) := by
  cases h with
  | refused _ cut | bad _ _ cut =>
    constructor <;> intro mem <;> have := cut.subset mem <;> simp at this
  | deterministic x eq ok cut =>
    constructor
    · intro mem; have := cut.subset mem; simp [(local_only ..).1] at this
    · intro mem; have := cut.subset mem; simp [(local_only ..).2] at this
      exact ⟨⟨x,eq⟩,ok,this⟩
  | external xs eq ok _ len cut =>
    constructor
    · intro mem; have := cut.subset mem; simp [(local_only ..).1] at this
      exact ⟨eq,ok,this.trans len⟩
    · intro mem; have := cut.subset mem; simp [(local_only ..).2] at this
  | fault k eq ok _ cut =>
    constructor
    · intro mem; have := cut.subset mem; simp at this; exact ⟨eq,ok,this⟩
    · intro mem; have := cut.subset mem; simp at this

end HostSources
