import ActorBatches.Coherence

namespace ActorBatches.Witness

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def subject := ActorTransfer.Witness.installed

def post (id seq x y : Nat) := Call.post ⟨id,seq,⟨x,y⟩⟩

def workload : Plan := [[⟨4,5⟩,⟨0,5⟩],[⟨6,0⟩,⟨5,1⟩]]

def submissions := [post 0 0 4 5,post 1 0 6 0,post 0 1 0 5,post 1 1 5 1]

def interrupted := submissions ++ [.service 0,.service 8]

def schedule := interrupted ++ [.service 2]

theorem accepted {p xs r} (ok : Policy p xs) :
    accepts subject p xs r = true ↔ replay p xs = some r := by
  simp [accepts,subject,ActorTransfer.Witness.linked,ActorTransfer.accepts,ok.1,
    (one_pass p xs).mpr ok.2.1,agrees_iff]

def response : Receipt → Option (Nat × Nat × Answer)
  | .drained n es a => some (n,es.length,a)
  | _ => none

/-- A zero limit does nothing. The long drain stops with one item
    pending after two supervised restarts and an unrecovered exhaustion.
    A subsequent call sees the committed count and processes that item. -/
theorem interrupted_drain :
    let r := predicted workload interrupted
    accepts subject workload interrupted r = true ∧
    r.receipts.filterMap response = [(0,0,.ok 0),(8,4,.error .exhausted)] ∧
    r.final.count = 5 ∧ r.final.balance = 0 ∧ r.final.restarts = 2 ∧
    r.final.queue = [⟨false,5,1⟩] := by decide +kernel

theorem continued :
    let r := predicted workload schedule
    accepts subject workload schedule r = true ∧
    r.receipts.filterMap response = [(0,0,.ok 0),(8,4,.error .exhausted),(2,1,.ok 1)] ∧
    r.final.count = 6 ∧ r.final.balance = 3 ∧ r.final.restarts = 2 ∧
    r.final.queue = [] := by decide +kernel

theorem refuses_extra (p xs r) :
    accepts {subject with inner := subject.inner.set 449 2} p xs r = false := by
  have bad := ActorTransfer.Witness.refuses_extra (script r.receipts) (lower r)
  exact Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (bad.symm.trans (refinement h)))

end ActorBatches.Witness
