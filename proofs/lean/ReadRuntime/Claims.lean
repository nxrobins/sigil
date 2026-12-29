import ReadRuntime.Boundary

namespace ReadRuntime
open CsvRead

def Service (a : Artifact) (r : Request) (h : Host) (m : Memory) (b : Nat) :=
  ∀ xs, Delivered r (h.world r) xs →
    verify a r h m b = some (.ran (path h r).exit.history
      ⟨if xs.length < b then .result (packed r.bump (header xs).length) else .exhausted,
        min (xs.length+1) b,(remember r.bump (xs.take b)).reverse⟩
      (if xs.length < b then .ok (header xs) else .fuel))

structure Meets (a : Artifact) : Prop where
  accepted : check a = true
  category : ∀ r, r.category = false → ∀ h m b, verify a r h m b = some .refused
  normal : ∀ h r m, Placed h.arena r m → machine h r m = some (path h r) ∧
    (∃ q ∈ routes, (path h r).visited = q.blocks ∧ q.blocks.length ≤ 24) ∧
    (path h r).exit.history = provider r (h.world r) ∧
    (path h r).exit.raw = (path h r).exit.result.raw
  trace : ∀ h r, let j := (path h r).exit.journal
    (hooks j = denial ↔ deniedAt h r) ∧ (hooks j = [] ↔ ¬ deniedAt h r)
  deny : ∀ h r, (∀ s o, ¬ Allowed r (h.world r) s o) →
    ∀ j, j <+: (path h r).exit.journal → (∀ e ∈ j, harmless e = true) ∧
      ∀ x : Heap, x.apply j = x
  identity : ∀ h r, r.category = true → r.input.length ≤ pathLimit →
    ((∀ j, j <+: (path h r).exit.journal → Safe r (h.world r) (visible j)) ↔
      Stable (h.world r) r)
  memory : ∀ h r m, Placed h.arena r m → r.category = true → Stable (h.world r) r →
    ∀ p xs, (path h r).exit.result = .data p xs →
      p + xs.length ≤ (after h r m).pages * page ∧ (after h r m).pages ≤ 256 ∧
      (after h r m).bump = p + xs.length ∧ Holds (after h r m).memory p xs ∧
      Holds (after h r m).memory 1024 r.input ∧
      ∀ k, k < p ∨ p + xs.length ≤ k → (after h r m).memory k = m k
  guest : ∀ h r m b, Placed h.arena r m → b < 18446744073709551616 →
    Stable (h.world r) r →
    verify a r h m b = replay a.guest r (h.world r) m b ∧ Service a r h m b ∧
    ∀ ys, (∃ hist obs, verify a r h m b = some (.ran hist obs (.ok ys))) ↔
      ∃ xs, Delivered r (h.world r) xs ∧ xs.length < b ∧ ys = header xs

theorem sound {a} : check a = true ↔ Meets a := by
  refine ⟨fun ok => ?_,Meets.accepted⟩
  refine ⟨ok,fun _ => category ok,?_,hook_iff,?_,fun _ _ => stability_iff,?_,?_⟩
  · intro h r m pos
    obtain ⟨q,listed,same⟩ := route h r
    exact ⟨executes pos,⟨q,listed,same,(enumerated q).2⟩,correspondence h r,packed_reply h r⟩
  · intro h r blocked j cut
    have safe := stop_before_read blocked j cut
    exact ⟨safe,fun x => before_read x j safe⟩
  · intro h r m pos cat stable p xs out
    obtain ⟨space,cap,bump,_⟩ := physical pos cat stable out
    exact ⟨space,cap,bump,destination pos cat stable out⟩
  · intro h r m b pos paid stable
    exact ⟨agrees ok pos paid stable,fun xs dom =>
      (consistent ok pos paid).trans (required pos stable dom b),
      fun ys => by rw [consistent ok pos paid]; exact delivered_iff pos stable b ys⟩

theorem only {a} : Meets a ↔ a = reference := sound.symm.trans exact

end ReadRuntime
