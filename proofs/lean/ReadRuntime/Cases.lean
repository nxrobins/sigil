import ReadRuntime.Claims

namespace ReadRuntime.Cases
open CsvRead CsvRead.Sample

def basic : Host := ⟨source.lookup,source.fetch,⟨1,true,true,true⟩⟩

theorem placed : Placed basic.arena request Sample.memory := ⟨by decide,by decide,placement⟩

theorem delivery : Delivered request (basic.world request) payload :=
  ⟨delivered_bytes.category,delivered_bytes.origin,delivered_bytes.fits,by decide +kernel⟩

theorem possible {a} (ok : Meets a) :
    (∃ hist obs, verify a request basic Sample.memory 7 = some (.ran hist obs (.ok [97,44,98]))) ∧
    (∃ hist obs, verify a request basic Sample.memory 6 = some (.ran hist obs .fuel)) := by
  have yes := (ok.guest basic request Sample.memory 7 placed (by decide) stable).2.1 payload delivery
  have short := (ok.guest basic request Sample.memory 6 placed (by decide) stable).2.1 payload delivery
  exact ⟨⟨_,_,yes⟩,⟨_,_,short⟩⟩

theorem incomplete : machine basic request Sample.memory 23 = none := by decide +kernel

theorem badCopy :
    let h := {basic with arena := {basic.arena with copyOK := false}}
    (path h request).exit.raw = -500 ∧ (after h request Sample.memory).bump = 1033 ∧
      (path h request).visited = Route.output.blocks := by decide +kernel

theorem visibleDeny :
    let r := {request with roots := [[[98]]]}
    hooks (path basic r).exit.journal = denial ∧ (path basic r).exit.raw = -403 ∧
    (path basic r).visited = Route.denied.blocks := by decide +kernel

def switched : Host :=
  {basic with fetch := fun _ => .interrupted {obj with key := 8} [97]}

theorem identity_required :
    (path switched request).exit.raw = -404 ∧
    ¬(∀ j, j <+: (path switched request).exit.journal →
      Safe request (switched.world request) (visible j)) := by
  refine ⟨by decide +kernel,?_⟩
  rw [stability_iff (by decide) (by decide)]
  intro same
  have changed := same "a/b" obj {obj with key := 8} (by decide +kernel) rfl (by decide) rfl
  exact (by decide : ({obj with key := 8} : Object) ≠ obj) changed

end ReadRuntime.Cases
