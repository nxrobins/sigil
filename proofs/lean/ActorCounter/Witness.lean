import ActorCounter.Check

namespace ActorCounter.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Independently compiled image, compared byte-for-byte by the replay. -/
def image : Bytes := [
  0,97,115,109,1,0,0,0,1,58,9,96,1,127,0,96,
  4,127,127,127,127,0,96,5,127,127,127,127,126,1,126,96,
  5,127,127,127,127,127,1,127,96,1,127,1,127,96,2,127,
  127,1,127,96,2,127,126,1,127,96,0,1,127,96,3,127,
  126,126,1,126,2,133,1,8,5,115,105,103,105,108,14,102,
  117,101,108,95,100,101,99,114,101,109,101,110,116,0,0,5,
  115,105,103,105,108,4,115,101,110,100,0,1,5,115,105,103,
  105,108,3,97,115,107,0,2,5,115,105,103,105,108,5,115,
  112,97,119,110,0,3,5,115,105,103,105,108,5,97,108,108,
  111,99,0,4,5,115,105,103,105,108,12,99,97,112,95,114,
  101,115,116,114,105,99,116,0,5,5,115,105,103,105,108,9,
  99,97,112,95,115,112,108,105,116,0,6,5,115,105,103,105,
  108,8,99,97,112,95,109,105,110,116,0,7,3,2,1,8,
  4,5,1,112,1,1,1,5,3,1,0,1,6,7,1,127,
  1,65,128,8,11,7,34,3,6,109,101,109,111,114,121,2,
  0,8,66,85,77,80,95,80,84,82,3,0,10,77,97,105,
  110,95,95,84,105,99,107,0,8,9,9,1,2,0,65,0,
  11,0,1,8,10,138,1,1,135,1,12,1,127,1,126,1,
  127,1,127,1,126,1,127,1,126,1,126,1,126,1,126,1,
  126,1,126,32,0,41,3,0,33,4,32,4,32,1,82,33,
  3,32,3,4,64,65,1,33,6,32,6,4,64,0,11,0,
  5,11,32,2,33,7,2,64,3,64,66,0,33,9,32,7,
  32,9,85,33,8,65,1,16,0,32,8,69,13,1,32,0,
  41,3,0,33,11,66,1,33,12,32,11,32,12,124,33,10,
  32,0,32,10,55,3,0,66,1,33,13,32,7,32,13,125,
  33,7,12,0,11,11,32,0,41,3,0,33,14,32,14,15,
  11]

def installed : Subject := ⟨.actor,image,none,"sigil","Main",2876357,"Main__Tick",635662282,8,136⟩

theorem linked : installed = reviewed := by decide +kernel

theorem refuses_double (cs r) :
    check {installed with image := image.set 374 2} cs r = false := by
  have h : accepts {installed with image := image.set 374 2} = false := by decide +kernel
  simp [check,h]

theorem accepted {cs r} (legal : cs.all wire = true) (bound : cs.length + 2 < modulus) :
    check installed cs r = true ↔ (concrete (initial 136) cs).map (report cs) = some r := by
  rw [valid_check]
  exact ⟨fun h => h.2.2.2,fun h => ⟨linked,bound,legal,h⟩⟩

theorem guarantee {cs r} (h : check installed cs r = true) :
    r.inputs = cs ∧ r.after.auth = root 136 ∧ r.after.balance ≤ 136 ∧
    r.after.count = ticks 136 r.events % modulus ∧
    r.events.flatMap Event.added = r.events.flatMap Event.removed ++ r.after.queue ∧
    Covers r.log ([.load,.spawned] ++ r.events.filterMap notice) := by
  obtain ⟨p,same,_,_,ok,count,order,_⟩ := all_cuts h (List.prefix_refl cs)
  rw [unique same h] at ok count order
  exact ⟨congrArg Report.inputs (checked h).2.1,ok.1,ok.2.2.1,count,order,(checked h).2.2⟩

def exampleScript := [Command.enqueue (request 0 136),.enqueue (request 136 1),.pump,.pump]

theorem example_run :
    ∃ r, check installed exampleScript r = true ∧ r.after = ⟨[],137,134,root 136⟩ ∧
      r.events = [.accepted (request 0 136),.accepted (request 136 1),
        .popped (request 0 136) (.guest .exhausted),.popped (request 136 1) (.guest (.value 137))] ∧
      r.log.retained = [.load,.spawned,.queued none "Tick",.queued none "Tick",.delivered none "Tick"] := by
  refine ⟨outcome installed exampleScript,?_,?_,?_,?_⟩ <;> decide +kernel

end ActorCounter.Witness
