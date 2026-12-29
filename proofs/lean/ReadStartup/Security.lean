import ReadStartup.Contract

namespace ReadStartup
open CsvRead ReadRuntime

/-- Only the reservation and write observations are compared. Startup
    calls alloc_from_bump and Memory::write directly, without response
    packing, a shim-exit hook or a path mediation decision. -/
theorem same_changes (w : Writes) (r : Request) (ok : r.input.length ≤ memoryLimit) :
    ReadHelpers.Output.output (fresh w) 1024 r.input =
      some ((reserve w r.input.length).response 1024 r.input,journal w r) :=
  ReadHelpers.Output.refines (by decide) (by unfold memoryLimit word at *; omega)

theorem entered {c r} (good : Ready c r) (h) :
    let host := connected h c.writes r
    let x := empty.apply (attempts c r)
    x = ReadRuntime.initial host r x.memory ∧
    dispatch host r x.memory = some (path host r) ∧
    (path host r).exit.raw = (path host r).exit.result.raw ∧
    hooks (attempts c r) = [] := by
  have ok : Fits c.writes r.input.length := good.2.2.2.2.2.2.2.2.1
  obtain ⟨bump,pos⟩ := placed (r:=r) h ok
  rw [(reached good).1]
  exact ⟨by simp only [← show prepared c.writes r = empty.apply (journal c.writes r) from rfl,
          ReadRuntime.initial,connected,← bump],
    sent pos,packed_reply ..,no_hook ..⟩

theorem deny {c r} (good : Ready c r) (h)
    (blocked : ∀ s o, ¬ Allowed r ((connected h c.writes r).world r) s o)
    (j : Journal) (cut : j <+: (path (connected h c.writes r) r).exit.journal) :
    (∀ e ∈ j, harmless e = true) ∧
    empty.apply (attempts c r ++ j) = prepared c.writes r := by
  have safe := stop_before_read blocked j cut
  exact ⟨safe,by rw [ReadRuntime.append,before_read _ _ safe,(reached good).1]; rfl⟩

theorem path_kept {c r} (good : Ready c r) (h) (cat : r.category = true)
    (stable : Stable ((connected h c.writes r).world r) r) {p xs}
    (done : (path (connected h c.writes r) r).exit.result = .data p xs) :
    let host := connected h c.writes r
    let x := empty.apply (attempts c r ++ (path host r).exit.journal)
    Holds x.memory 1024 r.input ∧ Holds x.memory p xs ∧ x.bump = p+xs.length ∧ x.pages ≤ 256 := by
  have ok : Fits c.writes r.input.length := good.2.2.2.2.2.2.2.2.1
  have pos := (placed (r:=r) h ok).2
  have eq := (entered good h).1
  rw [(reached good).1] at eq ⊢
  have post := (ReadRuntime.sound.mp (ReadRuntime.exact.mpr rfl)).memory _ _ _ pos cat stable p xs done
  dsimp only
  rw [ReadRuntime.append,eq]
  exact ⟨post.2.2.2.2.1,post.2.2.2.1,post.2.2.1,post.2.1⟩

end ReadStartup
