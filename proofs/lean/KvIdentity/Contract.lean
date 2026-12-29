import KvIdentity.Binding

namespace KvIdentity
open KeyValue

variable {b : Package} {i : Session} {log : List Ticket} {y : Snapshot}

theorem safety (ok : inspect b i log = some y)
    (exclusive : Exclusive i.disk) (disjoint : Separated i.context.dirs i.disk) :
    let j := log.map Ticket.event
    i.guestRun b = some i.result ∧
    Exclusive y.disk ∧ Separated i.context.dirs y.disk ∧
    view y.disk = observe (view i.disk) j ∧ y.memory = guest i.input j ∧
    Safe i.context.policy i.request i.service (view i.disk) j ∧
    (∀ e ∈ j, ∀ u ∈ uses e, allowed i.method u = true) ∧
    (i.result.code < 0 → ∀ s, y.disk.files (site s .value) = i.disk.files (site s .value)) ∧
    (∀ addr, y.disk.files addr ≠ i.disk.files addr →
      ∃ request g r, decode i.request = .ok request ∧ choose i.context request = some g ∧
        needed request.op r = true ∧
        addr = (g.id,leaf (stem (i.context.digest request.key)) r)) := by
  obtain ⟨pkg,rdy,j,part,rfl,rfl⟩ := acceptance.mp ok
  rw [recover]
  have actual : kind i.request.method = i.method := by
    simp only [Session.request,call]; cases i.method <;> rfl
  refine ⟨exact_result (checked (exact_package.mpr pkg)) ..,lifetimes exclusive _,
    isolation rdy part disjoint,physical ..,rfl,every_cut part,?_,fun h => failed part h,?_⟩
  · rw [← actual]; exact declared part
  · intro addr change
    obtain ⟨request,g,r,decoded,chosen,role,site,_⟩ := confined rdy part change
    exact ⟨request,g,r,decoded,chosen,role,site⟩

theorem two_steps_entry {k : Journal} {e f : Entry} (sub : k <+: [e,f]) :
      k = [] ∨ k = [e] ∨ k = [e,f] := by
    simp [List.prefix_cons_iff] at sub
    rcases sub with h | ⟨ys,rfl,h | h⟩ <;> simp_all

theorem denied {request} (h : gate i.context.policy i.request = .denied request)
    (ok : inspect b i log = some y) :
    y.disk = i.disk ∧ y.memory = i.input ∧ (∀ t ∈ log, t.touches = []) ∧
      i.result.code = -403 ∧ (y.returned = none ∨ y.returned = some (-403)) := by
  obtain ⟨_,_,j,sub,rfl,rfl⟩ := acceptance.mp ok
  have outcome := (KeyValue.denied h i.service (view i.disk)).1
  have code : i.result.code = -403 := by rw [Session.result,outcome]
  have none := (KeyValue.denied h i.service (view i.disk)).2 _ sub
  refine ⟨from_effects (as:=[]) (s:=⟨0,[]⟩) i.disk none.1,?_,?_,code,?_⟩
  · simp [snapshot,guest,none.1,applyInput]
  · have empty (d : Disk) (k : Journal) (no : effects k = []) :
        ∀ t ∈ stamp d k, t.touches = [] := by
      induction k generalizing d with
      | nil => simp [stamp]
      | cons e es ih =>
        cases e <;> simp [effects] at no
        all_goals
          intro t hit
          rw [stamp,List.mem_cons] at hit
          rcases hit with rfl | mem
          · rfl
          · exact ih _ (by simpa [effects] using no) _ mem
    exact empty _ _ none.1
  · by_cases done : j = i.result.journal <;> simp [snapshot,code,done]

theorem point {pre tail : List Ticket} {t : Ticket} {s a}
    (ok : inspect b i (pre ++ t :: tail) = some y) (event : t.event = .action s a) :
    t.touches = (roles a).map (mark (applyLog i.disk (pre.map Ticket.event)) s a) ∧
    ∃ req g, decode i.request = .ok req ∧
      choose i.context req = some g ∧ method a = which req.op ∧
      s = ⟨g.id,stem (i.context.digest req.key)⟩ ∧
      [.enter,.grant req (some s)] <+: pre.map Ticket.event ∧
      ∀ edits, edits <+: i.context.dirs.changes →
        ∃ route, ReadProvider.follow (i.context.dirs.system.atCut edits)
          i.context.dirs.root g.path = some route ∧ route.key = g.id ∧
          ∀ r ∈ roles a, i.context.dirs.system.atCut edits (site s r) = none := by
  obtain ⟨_,rdy,j,sub,seen,_⟩ := acceptance.mp ok
  have tag := (at_ordinal seen).1
  rw [event] at tag
  have eq := recover i.disk j
  rw [← seen,List.map_append,List.map_cons,event] at eq
  have mem : Entry.action s a ∈ j := by rw [← eq]; simp
  obtain ⟨req,g,perm,chosen,addr,held,serviceAt,order⟩ := authorized rdy sub mem
  refine ⟨congrArg Ticket.touches tag,req,g,perm.1,chosen,service serviceAt,addr,?_,?_⟩
  · rw [← eq] at order
    rcases List.prefix_or_prefix_of_prefix order (List.prefix_append _ _) with earlier | shorter
    · exact earlier
    · rcases two_steps_entry shorter with none | one | all
      · rw [none] at order; simp at order
      · rw [one] at order; simp at order
      · rw [all]; exact List.prefix_refl _
  · intro edits part
    obtain ⟨⟨route,path,key⟩,_,clean⟩ := fixed held part
    exact ⟨route,path,key,fun r use => clean r (serves serviceAt use)⟩


end KvIdentity
