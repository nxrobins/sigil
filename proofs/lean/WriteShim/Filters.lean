import WriteShim.Visibility

namespace WriteShim
open ReadDisclosure (Filter)

/-- The entry macro has a Debug-valued grant field. Its enabled
    dispatch and return are one block later than the exit macro. -/
def entryPaths : List (List Nat) :=
  [[0],[0,1,6,12,19],[0,1,2,3,4,6,12,19],[0,1,2,3,4,5,7,8,9,12,19],
   [0,1,2,3,4,5,7,8,10,11,12,19],
   [0,1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,18,19]]

def visit (x : Filter) :=
  if !x.compiled then [0]
  else
    let skip := [6,12,19]
    let run := if x.enabled then [13,14,15,16,17,18,19] else [19]
    [0,1] ++ (if !x.level then skip
      else [2,3,4] ++ (if !x.current then skip
        else [5,7,8] ++ (if !x.interested then [9,12,19] else [10,11,12] ++ run)))

theorem entry_paths (x : Filter) : visit x ∈ entryPaths ∧
    (18 ∈ visit x ↔ x.mode = .enabled) := by
  rcases x with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

def hooks (a b : Filter) : Hooks :=
  ⟨a.compiled,decide (18 ∈ visit a),decide (17 ∈ b.visit)⟩

theorem both (a b : Filter) (same : a.compiled = b.compiled) :
    visit a ∈ entryPaths ∧ b.visit ∈ ReadDisclosure.hookPaths ∧
    ((hooks a b).entry = true ↔ a.mode = .enabled) ∧
    ((hooks a b).exit = true ↔ b.mode = .enabled) ∧ (hooks a b).compiled = b.compiled :=
  ⟨(entry_paths a).1,(ReadDisclosure.paths b).1,by simp [hooks,(entry_paths a).2],
   by simp [hooks,(ReadDisclosure.paths b).2],same⟩

/-- Each interruption yields a prefix of the recorded signals.
    A trace subscriber may omit either call site. -/
theorem at_cut {b i out} (pass : run b i = some out)
    {cut} (part : cut <+: out.state.log) (a e : Filter) (same : a.compiled = e.compiled) :
    visit a ∈ entryPaths ∧ e.visit ∈ ReadDisclosure.hookPaths ∧
    ∃ z, i.route = some z ∧
      listen (hooks a e) cut <+: events (hooks a e)
        (FileWrite.exits i.body.length (WriteIdentity.journal i.job z i.body i.turns)) := by
  have h := both a e same
  obtain ⟨_,cap,z,obs,rfl⟩ := admitted.mp pass
  have rel := (machine obs).1
  have result := trace rel (hooks a e)
  have length : (i.call z).request.guest.body.len.toInt.toNat = i.body.length := by
    change (Int32.ofNat i.body.length).toInt.toNat = _
    have lt : i.body.length < 2^31 := by unfold FileWrite.bodyCap at cap; omega
    rw [Int32.toInt_ofNat_of_lt lt,Int.toNat_natCast]
  rw [length,Session.call,prepared] at result
  refine ⟨h.1,h.2.1,z,obs,?_⟩
  have sub : listen (hooks a e) cut <+: listen (hooks a e) (normal (i.call z)).log := by
    obtain ⟨rest,eq⟩ := part
    exact ⟨listen (hooks a e) rest,by simp [listen,Result.done] at eq ⊢; rw [← eq,List.filterMap_append]⟩
  rw [Session.call,result] at sub
  exact sub

end WriteShim
