import ReadDisclosure.Return
import ReadRuntime.Hook

namespace ReadDisclosure
open CsvRead ReadRuntime

theorem forbidden (h r) :
    deniedAt h r ↔ (path h r).exit.result = .error .forbidden := by
  constructor
  · rintro ⟨s,o,hit,no⟩
    rw [at_grant hit,admitted,no]; rfl
  change (path h r).exit.history.result = _ → _
  rw [correspondence]
  have law := protocol r (h.world r)
  generalize provider r (h.world r) = hst at *
  cases law with
  | denied size text found no =>
    exact fun _ => ⟨_,_,⟨size,text,found⟩,
      Bool.eq_false_iff.mpr (mt (allows_iff ..).mp no)⟩
  | reading _ step => cases step <;> simp [CsvRead.finish]
  | _ => simp [CsvRead.finish]

theorem actual_hooks (h r b) :
    hooks (path h r).exit.journal = announced (summarize b (path h r).exit.result) := by
  by_cases blocked : deniedAt h r
  · rw [(hook_iff h r).1.mpr blocked,(forbidden h r).mp blocked]; rfl
  rw [(hook_iff h r).2.mpr blocked]
  rw [forbidden] at blocked
  cases e : (path h r).exit.result with
  | error why => cases why <;> first | rfl | exact False.elim (blocked e)
  | data p xs => simp only [summarize]; split <;> rfl

theorem prefix_events (mode h r b j) (cut : j <+: (path h r).exit.journal) :
    listen mode (hooks j) <+: (view mode (summarize b (path h r).exit.result)).events := by
  change _ <+: listen _ (announced _)
  rw [← actual_hooks]
  obtain ⟨tail,eq⟩ := cut
  have merged := congrArg hooks eq
  rw [hooks_append] at merged
  rw [← merged]
  cases mode <;> simp [listen]

theorem at_most_one (mode h r j) (cut : j <+: (path h r).exit.journal) :
    listen mode (hooks j) = [] ∨
    (mode = .enabled ∧ deniedAt h r ∧
      listen mode (hooks j) =
        [⟨"sigil_runtime::ffi","TRACE","ffi_shim_exit","fs_read",-403,0⟩]) := by
  have early := prefix_events mode h r 0 j cut
  change _ <+: listen _ (announced _) at early
  rw [← actual_hooks] at early
  by_cases denied : deniedAt h r
  · rw [(hook_iff ..).1.mpr denied] at early
    cases mode with
    | enabled =>
      change _ <+: [record ("fs_read",-403,0)] at early
      have eq := List.prefix_iff_eq_take.mp early
      cases size : (listen .enabled (hooks j)).length with
      | zero => exact .inl (List.length_eq_zero_iff.mp size)
      | succ n => exact .inr ⟨rfl,denied,by rw [size] at eq; simpa [record] using eq⟩
    | _ => left; rfl
  · rw [(hook_iff ..).2.mpr denied] at early
    left
    simpa [listen] using early

end ReadDisclosure
