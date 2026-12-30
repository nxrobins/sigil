import WorkerReply.Claim

namespace WorkerReply
open Functional.Wasm hiding Bytes Request
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def nonce : Digest := ⟨List.range 32 |>.map UInt8.ofNat,by decide⟩

/-- Literal version, operation, field order and byte order, using a
    short synthetic companion to test framing independently of policy. -/
theorem request_layout :
    frame ⟨nonce,[88],[65],[66,67],[68],[69],0x0102030405060708,[255,0]⟩ =
      [83,73,71,73,76,45,87,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
       16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,1,88,
       0,0,0,1,65,0,0,0,2,66,67,0,0,0,1,68,0,0,0,1,69,
       1,2,3,4,5,6,7,8,0,0,0,2,255,0] := by decide +kernel

private def literal : Bytes :=
  [83,73,71,73,76,45,87,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
   16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]

theorem reply_layout :
    decode nonce (literal ++ [1,2,3,4,5,6,7,8,0,0,0,2,255,0]) =
      some ⟨#[255,0],0x0102030405060708⟩ ∧
    decode nonce literal = none ∧ strip nonce literal = some [] ∧
    decode nonce (literal ++ [1,2,3,4,5,6,7,8,0,0,0,2,255,0,10]) = none ∧
    decode nonce (literal ++ [1,2,3,4,5,6,7,8,0,0,0,2,255]) = none := by decide +kernel

private def sampleReads (eof : Bool) (status : Option (Bool × Nat)) : Start :=
  .sent ⟨[⟨1,[8]⟩,⟨2,[]⟩,⟨3,[9]⟩],4,eof,⟨[5],status⟩⟩

theorem deadline_priority :
    transport [] (sampleReads true (some (true,9999999999))) = .received [8,9] ∧
    transport [] (sampleReads true (some (true,10000000000))) = .deadline ∧
    transport [] (sampleReads true (some (false,10000000000))) = .failed ∧
    transport [] (sampleReads false (some (true,10000000000))) = .failed ∧
    transport [] (sampleReads true none) = .failed ∧
    transport [] (.sent ⟨[],10000000000,false,⟨[],none⟩⟩) = .deadline ∧
    transport [] (.sent ⟨[],1,true,⟨[10000000000],none⟩⟩) = .deadline := by decide +kernel

theorem overflow_priority (request wire : Bytes)
    (frameLarge : request.length = 4330755) (replyLarge : wire.length = 4149) :
    transport request .deadline = .failed ∧
    transport [] (.sent ⟨[⟨0,wire⟩],10000000000,true,⟨[],none⟩⟩) = .failed ∧
    transport [] (.sent ⟨[⟨10000000000,wire⟩],10000000000,true,⟨[],none⟩⟩) = .deadline := by
  simp [transport,frameLarge,drain,replyLarge,wall]

theorem delivery_priority :
    verdict ⟨#[],0⟩ (timed {} 10000000000) true = .refused .assumptions ∧
    verdict ⟨#[],0⟩ (timed {} 10000000000) false = .refused .rejected ∧
    verdict ⟨#[],0⟩ (timed {finalLease := false} 10000000000) false = .refused .assumptions ∧
    verdict ⟨#[],0⟩ (timed {recheck := some .unproved} 10000000000) false =
      .refused .unproved := by decide +kernel
theorem hash_target {α : Type} (d : Deployment.Publication α) (c : Call) (o : Observation α) :
    tag d c o = o.link.hash (frame (request d c o.link)) := rfl

theorem deadline_refusal {α : Type} [DecidableEq α] {d : Deployment.Publication α}
    {c : Call} {g e} {o : Observation α} (started : Ready d c g e)
    (late : result d c o = .deadline) :
    decideCall d c g e o = ⟨.transport,.refused .assumptions⟩ := by
  simp [decideCall,observe,late,Admission.run,started.1,started.2,receive,settle]

end WorkerReply
