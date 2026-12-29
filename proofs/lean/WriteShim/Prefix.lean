import WriteShim.Footprint
import WriteIdentity.Contract

namespace WriteShim
open FileWrite
variable {c : Call} {r : Result} {p : Path} {cut : List Action}

theorem project_cut (rel : Relates c r) (part : cut <+: r.log) :
    erase cut <+: history c.request c.world c.turns := by
  rw [← rel.1]
  obtain ⟨rest,eq⟩ := part
  exact ⟨erase rest,by simp [erase,← eq]⟩

theorem any_cut (rel : Relates c r) (part : cut <+: r.log)
    (safe : Stable c.request c.world) (files) :
    (∀ a ∈ cut, ∀ u ∈ (kind a).uses, u.permitted = true) ∧
    (observed files (erase cut) = files ∨ OpenCut c.request c.world (erase cut) files) ∧
    ∀ o, (¬ ∃ xs, Authorized c.request c.world o xs) → observed files (erase cut) o = files o :=
  ⟨fun a mem => (allowed cut a mem).2,every_cut safe (project_cut rel part) files,
    fun o no => frame safe (project_cut rel part) files o no⟩

def openingAt (p : Path) : Action := .model (.mediate (.openUnix p))

theorem open_only (rel : Relates c r) (mem : openingAt p ∈ r.log) :
    ∃ o xs, Authorized c.request c.world o xs ∧ p = o.path := by
  apply FileWrite.opens_only
  have reached : Entry.mediate (.openUnix p) ∈ history c.request c.world c.turns := by
    rw [← rel.1]
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  unfold history at reached
  rcases List.mem_append.mp reached with pre | later
  · simpa using List.mem_map.mp pre
  · cases result : (mediate c.request c.world).result <;> simp [result,tail] at later

theorem through_open (c : Call) {s o xs} (dec : decode c.request.guest = .ok (s,xs))
    (hit : c.resolve s = .found o) (grant : c.request.allows o.path = true) :
    opening s o <+: (normal c).log := by
  obtain ⟨m,raw,mem,bump,path,name,bytes⟩ := FileWrite.decoded.mp dec
  simp only [normal,mem,bump,path,text,name,afterText,bytes,afterLookup,hit,afterGrant,grant,if_true]
  cases c.openAt o.path <;>
    simp only [rejected,cleanup,finished,List.append_assoc] <;> exact ⟨_,rfl⟩

theorem through (a b : List Action) (x : Action)
    (pre : a ++ [x] <+: b) (sub : cut <+: b) (mem : x ∈ cut) (fresh : x ∉ a) :
    a ++ [x] <+: cut := by
  rcases List.prefix_or_prefix_of_prefix pre sub with done | shorter
  · exact done
  rcases FileWrite.prefix_split shorter with left | ⟨rest,rfl,part⟩
  · exact (fresh (left.subset mem)).elim
  rw [List.prefix_cons_iff] at part
  rcases part with rfl | ⟨ys,rfl,last⟩
  · exact (fresh (by simpa using mem)).elim
  · simp at last; subst ys; exact List.prefix_refl _

/-- Opening requires the earlier true decision, the correct request
    and the no-follow option already in the observed prefix. -/
theorem at_use (part : cut <+: (normal c).log) (mem : openingAt p ∈ cut) :
    ∃ s o xs g, p = o.path ∧ decode c.request.guest = .ok (s,xs) ∧
      c.resolve s = .found o ∧ ReadProvider.first p c.request.writeRoots = some g ∧
      g ∈ c.request.writeRoots ∧ g <+: p ∧ opening s o <+: cut := by
  obtain ⟨o,xs,⟨s,dec,hit,granted⟩,rfl⟩ := open_only (refinement c) (part.subset mem)
  have yes := (allows_iff _ _).mpr granted
  have first : (ReadProvider.first o.path c.request.writeRoots).isSome = true :=
    (ReadProvider.grants ⟨[],c.request.writeRoots,false⟩ o.path).trans yes
  obtain ⟨g,eq⟩ := Option.isSome_iff_exists.mp first
  obtain ⟨within,pre,post,roots,_⟩ := ReadProvider.chosen eq
  refine ⟨s,o,xs,g,rfl,dec,hit,eq,by rw [roots]; simp,within,?_⟩
  let lead := checkedAt s o true ++ [.inside .new,.inside .writable,.inside .create,
    .inside .truncate,.inside .noFollow]
  have eqL : opening s o = lead ++ [openingAt o.path] := rfl
  rw [eqL]
  apply through _ _ _ (eqL ▸ through_open c dec hit yes) part mem
  simp [lead,checkedAt,looked,bodyInput,pathInput,entered,openingAt]

end WriteShim
