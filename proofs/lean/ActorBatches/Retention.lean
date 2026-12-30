import ActorBatches.Progress

namespace ActorBatches
open ActorTransfer

/-- Replay retention with two counters and a single suffix copy.
    Avoid appending each new element to an ever growing audit list. -/
def sizes (l : Log) := (l.lost,l.retained.length)

def increase (size : Nat × Nat) (_ : Notice) : Nat × Nat :=
  let n := size.2+1
  if n > limit*2 then (size.1 + (n-limit),limit) else (size.1,n)

theorem lengths (l n) : sizes (record l n) = increase (sizes l) n := by
  simp only [record,increase,sizes,List.length_append,List.length_singleton]
  split
  · simp only [List.length_drop,List.length_append,List.length_singleton]
    exact Prod.ext rfl (by simp only;omega)
  simp

theorem count (l : Log) (ns : List Notice) : sizes (ns.foldl record l) = ns.foldl increase (sizes l) := by
  induction ns generalizing l with
  | nil => rfl
  | cons n ns ih => rw [List.foldl_cons,List.foldl_cons,ih,lengths]

def audit (es : List Event) : Log :=
  let ns := es.filterMap notice
  let lost := (ns.foldl increase (0,10)).1
  ⟨lost,(opening ++ ns).drop lost⟩

theorem log_exact (es : List Event) : audit es = project es := by
  have same : (project es).lost = ((es.filterMap notice).foldl increase (0,10)).1 :=
    congrArg Prod.fst (count ⟨0,opening⟩ (es.filterMap notice))
  rw [audit,← same,(retention es).2.1]

end ActorBatches
