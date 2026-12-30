import ActorTransfer.Check

namespace ActorTransfer.Witness
open ActorCounter (Bytes modulus)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def image : Bytes := [
  0,97,115,109,1,0,0,0,1,68,11,96,1,127,0,96,
  4,127,127,127,127,0,96,5,127,127,127,127,126,1,126,96,
  5,127,127,127,127,127,1,127,96,1,127,1,127,96,2,127,
  127,1,127,96,2,127,126,1,127,96,0,1,127,96,1,127,
  1,126,96,2,127,127,0,96,3,127,126,126,1,126,2,133,
  1,8,5,115,105,103,105,108,14,102,117,101,108,95,100,101,
  99,114,101,109,101,110,116,0,0,5,115,105,103,105,108,4,
  115,101,110,100,0,1,5,115,105,103,105,108,3,97,115,107,
  0,2,5,115,105,103,105,108,5,115,112,97,119,110,0,3,
  5,115,105,103,105,108,5,97,108,108,111,99,0,4,5,115,
  105,103,105,108,12,99,97,112,95,114,101,115,116,114,105,99,
  116,0,5,5,115,105,103,105,108,9,99,97,112,95,115,112,
  108,105,116,0,6,5,115,105,103,105,108,8,99,97,112,95,
  109,105,110,116,0,7,3,4,3,8,9,10,4,5,1,112,
  1,3,3,5,3,1,0,1,6,7,1,127,1,65,128,8,
  11,7,65,5,6,109,101,109,111,114,121,2,0,8,66,85,
  77,80,95,80,84,82,3,0,11,77,97,105,110,95,95,83,
  116,97,114,116,0,8,12,87,111,114,107,101,114,95,95,105,
  110,105,116,0,9,12,87,111,114,107,101,114,95,95,84,105,
  99,107,0,10,9,11,1,2,0,65,0,11,0,3,8,9,
  10,10,184,4,3,155,3,30,1,127,1,127,1,126,1,127,
  1,126,1,126,1,127,1,127,1,127,1,126,1,126,1,126,
  1,127,1,127,1,127,1,126,1,127,1,126,1,127,1,127,
  1,126,1,126,1,127,1,127,1,127,1,126,1,127,1,126,
  1,127,1,127,32,0,40,2,0,33,1,66,5,33,3,32,
  3,66,0,83,4,64,0,11,32,1,32,3,16,6,33,2,
  65,1,16,0,65,250,140,167,152,125,65,0,16,4,33,4,
  32,4,65,0,32,2,65,2,16,3,33,4,66,3,33,5,
  66,1,33,6,65,1,16,0,65,16,16,4,33,7,32,7,
  32,5,55,3,0,32,7,32,6,55,3,8,65,16,16,4,
  33,8,32,8,32,5,55,3,0,32,8,32,6,55,3,8,
  65,16,33,9,65,1,16,0,32,4,65,159,151,209,247,1,
  32,8,32,9,16,1,66,0,33,11,66,2,33,12,65,1,
  16,0,65,16,16,4,33,13,32,13,32,11,55,3,0,32,
  13,32,12,55,3,8,65,16,16,4,33,14,32,14,32,11,
  55,3,0,32,14,32,12,55,3,8,65,16,33,15,66,5,
  33,16,65,1,16,0,32,4,65,159,151,209,247,1,32,14,
  32,15,32,16,16,2,33,10,66,2,33,18,32,10,32,18,
  82,33,17,32,17,4,64,65,1,33,20,32,20,4,64,0,
  11,0,5,11,66,1,33,22,65,1,16,0,65,16,16,4,
  33,23,32,23,32,10,55,3,0,32,23,32,22,55,3,8,
  65,16,16,4,33,24,32,24,32,10,55,3,0,32,24,32,
  22,55,3,8,65,16,33,25,66,5,33,26,65,1,16,0,
  32,4,65,159,151,209,247,1,32,24,32,25,32,26,16,2,
  33,21,66,3,33,28,32,21,32,28,82,33,27,32,27,4,
  64,65,1,33,30,32,30,4,64,0,11,0,5,11,32,21,
  15,11,16,1,1,126,66,0,33,2,32,0,32,2,55,3,
  0,15,11,135,1,12,1,127,1,126,1,127,1,127,1,126,
  1,127,1,126,1,126,1,126,1,126,1,126,1,126,32,0,
  41,3,0,33,4,32,4,32,1,82,33,3,32,3,4,64,
  65,1,33,6,32,6,4,64,0,11,0,5,11,32,2,33,
  7,2,64,3,64,66,0,33,9,32,7,32,9,85,33,8,
  65,1,16,0,32,8,69,13,1,32,0,41,3,0,33,11,
  66,1,33,12,32,11,32,12,124,33,10,32,0,32,10,55,
  3,0,66,1,33,13,32,7,32,13,125,33,7,12,0,11,
  11,32,0,41,3,0,33,14,32,14,15,11]

def installed : Subject :=
  ⟨.actor,image,none,"sigil","Main",2876357,3796193677,"Worker",3540633210,519326623,
    ["Main__Start","Worker__init","Worker__Tick"],[8,8],true,192⟩

theorem linked : installed = expected := by decide +kernel

/-- A second v9-certified module requests an extra deferred increment. -/
theorem refuses_extra (cs r) :
    check {installed with inner := image.set 449 2} cs r = false := by
  have h : accepts {installed with inner := image.set 449 2} = false := by decide +kernel
  simp [check,h]

theorem accepted {cs r} (ok : legal cs) :
    check installed cs r = true ↔ actual cs = some r := by
  rw [sound_check]
  exact ⟨fun h => h.2.2,fun h => ⟨linked,ok,h⟩⟩

theorem guarantee {cs r} (h : check installed cs r = true) :
    r.commands = cs ∧ r.origin = readyHost ∧ sound r.final ∧
    Conserved 192 r.final.ledger ∧
    (∀ q, give r.final.ledger q = none ∧ splitOff r.final.ledger q = none) ∧
    [deferred] ++ r.events.flatMap Event.add = r.events.flatMap Event.remove ++ r.final.queue ∧
    r.final.restarts = (r.events.map Event.reset).sum ∧
    r.log.lost + r.log.retained.length < modulus := by
  obtain ⟨p,ok,_,o,v,c,q,n,_,b⟩ := all_cuts h (List.prefix_refl cs)
  have same := unique ok h
  subst p
  have command : r.commands = cs := congrArg Report.commands (checked h).2.2
  rw [v.1] at c ⊢
  exact ⟨command,o,v,c,unique_move.2,q,n,b⟩

def history : List Cmd :=
  [.pump,send 4 5,send 6 0,send 0 5,send 5 1,.pump,.pump,.pump,.pump]

/-- After two restarts the third error leaves count five. A new
    message can observe it and complete. -/
theorem replay_boundary :
    let r := outcome history
    check installed history r = true ∧ r.final.count = 6 ∧ r.final.balance = 3 ∧
    r.final.restarts = 2 ∧ r.final.queue = [] ∧
    r.events.filterMap drain = [.one,.one,.one,.exhausted,.one] ∧
    r.events.filterMap notice =
      [.done true,.tick false,.tick false,.tick false,.tick false,.restarted 1,
       .restarted 2,.done false] := by decide +kernel

end ActorTransfer.Witness
