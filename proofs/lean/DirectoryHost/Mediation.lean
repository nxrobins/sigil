import DirectoryHost.History

namespace DirectoryHost
open ReadProvider (first follow absolute normal apart applyEdits)
variable {w : World} {c : Call} {a : Attempt} {q : Permit} {b : Batch}

theorem mediated (h : run w c a = some (.allowed q (.opened b))) :
    q.base <+: q.path ∧
    (∃ left right, w.roots = left ++ q.base :: right ∧
      ∀ r ∈ left, ¬ r <+: q.path) ∧
    (∃ parent, follow w.tree w.root q.base = some parent ∧
      parent.used <+: q.trail.used ∧ ∀ before, before <+: w.edits →
        follow (applyEdits w.tree before) w.root q.base = some parent ∧
        follow (applyEdits w.tree before) w.root q.path = some q.trail ∧
        q.trail.key = b.handle.key) := by
  obtain ⟨⟨_,_,_,_,grant,hit⟩,_,safe,key,_⟩ := opened.mp h
  obtain ⟨sub,firstHit⟩ := ReadProvider.chosen grant
  obtain ⟨parent,eq,used,stable⟩ := ReadProvider.ancestor (es := w.edits) hit sub
  exact ⟨sub,firstHit,parent,eq,used,fun _ cut =>
    ⟨stable _ cut safe,ReadProvider.protected_prefix hit safe cut,key⟩⟩

theorem requested (ok : Authorized w c q) :
    ∃ raw, raw = (c.input.memory.drop c.arg.ptr.toInt.toNat).take c.arg.len.toInt.toNat ∧
      0 ≤ c.arg.ptr.toInt ∧ 0 ≤ c.arg.len.toInt ∧
      raw.length = c.arg.len.toInt.toNat ∧ raw.length ≤ 65536 ∧
      c.arg.ptr.toInt.toNat + raw.length ≤ c.input.memory.length ∧
      HttpHost.utf raw = some q.request := by
  have h := ok.2.1
  unfold decode HttpHost.readText at h
  (repeat' split at h) <;> try contradiction
  rename_i bs cp _ s txt
  obtain ⟨p,n,len,cap,sz,eq⟩ := FileWrite.exact_copy cp
  cases h
  exact ⟨_,eq,p,n,len,cap,sz,txt⟩

theorem bad_text {e} (h : run w c a = some (.text e)) : e = -400 ∨ e = -413 := by
  have pick := (Option.filter_eq_some_iff.mp h).1
  unfold select at pick
  (repeat' split at pick) <;> simp only [Option.pure_def,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,Route.text.injEq] at pick <;>
    try contradiction
  · rename_i eq
    subst e
    unfold decode HttpHost.readText at eq
    (repeat' split at eq) <;> cases eq
    · apply HttpShim.bounds; assumption
    · decide
  · obtain ⟨_,_,t⟩ := pick
    split at t <;> simp [Option.bind_eq_some_iff] at t

theorem denied {s p} : run w c a = some (.denied s p) ↔
    c.input.exports = true ∧ decode c = .pass s ∧ w.resolve s = some (absolute p) ∧
    normal p = true ∧ first p w.roots = none := by
  constructor
  · intro h
    have pick := (Option.filter_eq_some_iff.mp h).1
    unfold select at pick
    (repeat' split at pick) <;> simp only [Option.pure_def,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq] at pick <;> try contradiction
    obtain ⟨r,hp,t⟩ := pick
    obtain ⟨norm,rfl⟩ := ReadProvider.decoded.mp hp
    cases grant : first r w.roots <;> simp [grant,Option.bind_eq_some_iff] at t
    obtain ⟨rfl,rfl⟩ := t
    simp_all
  · rintro ⟨ex,txt,res,norm,none⟩
    simp [run,select,ex,txt,res,ReadProvider.render norm,none,consistent]

theorem unresolved {s} : run w c a = some (.missing s) ↔
    c.input.exports = true ∧ decode c = .pass s ∧ w.resolve s = none := by
  constructor
  · intro h
    have pick := (Option.filter_eq_some_iff.mp h).1
    unfold select at pick
    (repeat' split at pick) <;> simp only [Option.pure_def,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,Route.missing.injEq] at pick <;>
      try contradiction
    · obtain ⟨_,_,t⟩ := pick
      split at t <;> simp [Option.bind_eq_some_iff] at t
    · subst s; rename_i n; simp_all; exact Option.eq_none_iff_forall_not_mem.mpr n
  · rintro ⟨ex,txt,res⟩
    simp [run,select,ex,txt,res,consistent]

end DirectoryHost
