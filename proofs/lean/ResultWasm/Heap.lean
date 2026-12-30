import ResultWasm.Trace
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def Updates (a : Arena) : Option Proposal → Prop
  | none => True
  | some p => Change a p.signal p.dest.arena

theorem invoke_updates (o v i k rest a) : Updates a (invoke o v i k rest a) := by
  unfold invoke
  split
  · simp [move,Updates,Change,State.arena,writes,reservation]
  · rename_i n _
    split <;> simp [move,Updates,Change,State.arena,writes,reservation,Arena.data,
      Slot.data,Arena.bump,Slot.width]
  · rename_i j _ _ _ _
    cases resolve o j with
    | none => simp [Updates]
    | some r =>
      simp only [Option.bind_eq_bind,Option.bind]
      unfold guard
      split <;> simp [move,Updates,Change,State.arena,writes,reservation]

theorem op_updates (o v xs i k rest a) : Updates a (performAtom o v xs i k rest a) := by
  unfold performAtom
  dsimp only
  split
  all_goals first
    | exact invoke_updates ..
    | exact unchanged _
    | exact True.intro
    | solve | simp [move,Updates,Change,State.arena,writes,reservation]
    | skip
  all_goals
    try simp only [Option.bind_eq_bind,Option.bind]
  all_goals
    split <;> simp [move,Updates,Change,State.arena,writes,reservation,Arena.data,Slot.data,
        Arena.bump,Slot.width,bytes,List.append_assoc, *]

theorem proposal_updates (o v xs s) : Updates s.arena (propose o v xs s) := by
  cases s with
  | initialized | returned => trivial
  | live f rest a =>
    rcases f with ⟨pc,l,r,s⟩
    cases pc with
    | step => exact op_updates ..
    | block => exact unchanged a
    | done => cases l <;> first | exact unchanged a | trivial
    | branch | whenTrue =>
      simp only [State.arena,propose,choose]
      split <;> first | exact unchanged a | trivial

theorem Step.updates {o v xs s e t} (h : Step o v xs s e t) : Change s.arena e t.arena := by
  cases h with
  | intro eq _ =>
    have a := proposal_updates o v xs s
    rw [eq] at a
    exact a

theorem Path.updates {o v xs s q t} (h : Path o v xs s q t) :
    t.arena.data = s.arena.data ++ written (observed q) ∧
    t.arena.bump = s.arena.bump + reserved (observed q) := by
  induction h with
  | nil => simp [observed,written,reserved]
  | @cons s e t q u first _ ih =>
    rw [ih.1,ih.2,first.updates.1,first.updates.2]
    cases e <;> simp [observed,written,reserved,writes,reservation,Nat.add_assoc]

end ResultWasm
