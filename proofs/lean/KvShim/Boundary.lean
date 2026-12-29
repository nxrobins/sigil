import KvShim.Cuts

namespace KvShim
open KeyValue
open KvIdentity (Session Use allowed)

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

theorem final_only (r : Route) :
    (tags (visits r).dropLast).contains .returned = false ∧ (visits r).length ≤ bound := by
  cases r <;> (try cases ‹Kind›) <;> decide +kernel

theorem prior {i vs} (sub : vs <+: path i) (ne : vs ≠ path i) :
    evaluate (evidence i) (tags vs) = none := by
  have short : vs.length ≤ (path i).length - 1 := by
    have le := sub.length_le
    have neq : vs.length ≠ (path i).length := ne ∘ sub.eq_of_length
    omega
  have before : vs <+: (path i).dropLast := by
    rw [List.dropLast_eq_take]
    have p := List.prefix_iff_eq_take.mp sub
    exact List.prefix_iff_eq_take.mpr (by rw [List.take_take,Nat.min_eq_left short]; exact p)
  have no : (tags vs).getLast? ≠ some Tag.returned := by
    intro finish
    obtain ⟨xs,h⟩ := List.getLast?_eq_some_iff.mp finish
    have clean := (final_only (evidence i).route).1
    change (tags (path i).dropLast).contains .returned = false at clean
    obtain ⟨ys,eq⟩ := before
    have hr : tags (vs ++ ys) = tags vs ++ tags ys := by simp [tags]
    rw [←eq,hr,h] at clean
    simp at clean
  rw [evaluate,if_pos (bne_iff_ne.mpr no)]

/-- This over-approximation includes reads and potential write effects
    even when a library call returns early. Local argument and Result
    temporaries and dropping those values have no shared domain. -/
def uses : Tag → List Use
  | .entry | .denyExit | .getExit | .putExit | .deleteExit => [.log]
  | .exports | .namespaceArg | .keyArg | .valueArg => [.guestIn]
  | .readGrant => [.reads]
  | .writeGrant => [.writes]
  | .stage | .cleanup => [.tempIn,.tempOut]
  | .rename => [.tempIn,.tempOut,.publishedIn,.publishedOut]
  | .remove => [.publishedIn,.publishedOut]
  | .read => [.publishedIn]
  | .output => [.guestIn,.guestOut]
  | _ => []

def discipline (r : Route) (ts : List Tag) : Bool :=
  ts.all fun t => (uses t).all (allowed r.method)

theorem domains (r : Route) : discipline r (sequence r) = true := by
  cases r <;> (try cases ‹Kind›) <;> decide +kernel

theorem permitted {i vs} (sub : vs <+: path i) :
    ∀ a ∈ tags vs, ∀ u ∈ uses a, allowed i.method u = true := by
  have full := domains (evidence i).route
  rw [←(executes _).2] at full
  change discipline _ (tags (path i)) = true at full
  obtain ⟨tail,eq⟩ := sub
  have join : tags (vs ++ tail) = tags vs ++ tags tail := by simp [tags]
  rw [←eq,join,discipline,List.all_append,Bool.and_eq_true] at full
  intro a ha u hu
  rw [←(meaning i).2.1]
  exact List.all_eq_true.mp (List.all_eq_true.mp full.1 a ha) u hu

end KvShim
