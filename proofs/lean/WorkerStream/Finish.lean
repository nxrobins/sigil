import WorkerStream.End

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Wait and process group observations. Interrupted waitid calls are
    silent. Each unsuccessful poll that reports a running child checks
    time before sleeping. The group leader stays unreaped until finish. -/
inductive Group where
  | signalled | absent | permission | other
deriving DecidableEq

inductive Platform where
  | linux | darwin
deriving DecidableEq

structure Wait where
  polls : List Nat
  pollExit : Bool
  finishExit : Bool
  group : Group
  waited : Bool
  exitZero : Bool
  elapsed : Nat

def groupOK (os : Platform) (x : Wait) : Bool :=
  match x.group with
  | .signalled | .absent => true
  | .permission => os == .darwin && x.finishExit
  | .other => false

def status (os : Platform) (x : Wait) : Exit :=
  ⟨x.polls,
   if x.pollExit && x.finishExit && groupOK os x && x.waited && x.exitZero
   then some (true,x.elapsed) else none⟩

def Reaped (os : Platform) (x : Wait) : Prop :=
  (∀ t ∈ x.polls, t < wall) ∧ x.pollExit = true ∧ x.finishExit = true ∧
    (x.group = .signalled ∨ x.group = .absent ∨ (os = .darwin ∧ x.group = .permission)) ∧
    x.waited = true ∧ x.exitZero = true ∧ x.elapsed < wall

theorem clean_iff (os : Platform) (x : Wait) :
    Clean (status os x) ↔ Reaped os x := by
  unfold Clean status Reaped
  simp only [Bool.and_eq_true]
  split_ifs <;> cases gr : x.group <;> simp [groupOK,gr] at * <;> grind

/-- Only the pieces produced by the FIFO enter the old reader model.
    No child snapshot or caller-selected wire data is supplied. -/
def returned (os : Platform) (wait : Wait) (s : Schedule) (parts : List Attempt) : Start :=
  .sent ⟨parts,s.eofTime,s.eof,status os wait⟩

theorem received_iff {response s parts} (ok : channel .response response s = .ok parts)
    (request : Bytes) (os : Platform) (wait : Wait) (bs : Bytes) :
    Received request (returned os wait s parts) bs ↔
      request.length ≤ 4330754 ∧ Reaped os wait ∧ response = bs := by
  obtain ⟨exact,size,eof,times⟩ := faithful ok
  obtain ⟨last,early⟩ := times rfl
  change response.length ≤ 4148 at size
  simp only [Received,returned,Start.sent.injEq,← clean_iff]
  constructor
  · rintro ⟨fits,r,rfl,finish,eq,_⟩
    exact ⟨fits,finish.2.2.2,exact.symm.trans eq.symm⟩
  · rintro ⟨fits,clean,rfl⟩
    exact ⟨fits,_,rfl,⟨early,last,eof,clean⟩,exact.symm,size⟩

def immediate : Wait := ⟨[],true,true,.signalled,true,true,0⟩

theorem immediate_clean (os : Platform) : Reaped os immediate := by
  simp [Reaped,immediate,wall]
end WorkerStream
