import DirectCalls.Frames

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Tool Byte)

-- Start from the unmetered block, with a split at any original call.
-- There are separate cuts before the debit, after it and after the call.
def beforePay (ops : List Op) := (ops.flatMap inject).length

theorem pair_layout (ops tail : List Op) (dst j a : Nat) (exit : Exit) :
    ∃ after, (Block.mk (ops ++ .call dst j a :: tail) exit).meter.ops =
      ops.flatMap inject ++ .pay :: .call dst j a :: after := by
  cases exit <;> simp [Block.meter,List.flatMap_append,inject]

theorem both_cuts {t d xs b k pc ops tail dst j a exit}
    (live : (position t d xs b k).phase = .live pc)
    (read : (entry t).blocks[pc]? = some ⟨ops ++ .call dst j a :: tail,exit⟩) :
    let n := beforePay ops
    let p := point t d xs b k
    p (n+1) = charge (p n) ∧ p (n+2) = act (supply t d) (p (n+1)) (.call dst j a) := by
  have fetch : (entry t).meter.blocks[pc]? =
      some (Block.mk (ops ++ .call dst j a :: tail) exit).meter := by
    simp [Fn.meter,read]
  obtain ⟨after,h⟩ := pair_layout ops tail dst j a exit
  have first := op_cut live fetch h
  have next : (Block.mk (ops ++ .call dst j a :: tail) exit).meter.ops =
      (ops.flatMap inject ++ [.pay]) ++ .call dst j a :: after := by simp [h]
  have second := op_cut live fetch next
  simp only [List.length_append,List.length_singleton] at second
  exact ⟨first.trans (paid (supply t d) _),second⟩

def charged (s : State) :=
  {s with world.credit := s.world.credit - 1,world.log := .debit :: s.world.log}

def denied (s : State) :=
  {s with phase := .exhausted,world.log := .refused :: s.world.log}

theorem at_debit {t d} (ok : implementsLaw t d = true) {xs : Array Byte}
    (hx : xs.size ≤ t.limit) {b k pc ops tail dst j a exit}
    (live : (position t d xs b k).phase = .live pc)
    (read : (entry t).blocks[pc]? = some ⟨ops ++ .call dst j a :: tail,exit⟩)
    (arrived : (point t d xs b k (beforePay ops)).phase = .live pc) :
    let n := beforePay ops
    let p := point t d xs b k
    let s := p n
    if s.world.credit = 0 then
      p (n+1) = denied s ∧ p (n+2) = denied s ∧ readResult (p (n+2)) = none
    else p (n+1) = charged s ∧ j = 0 ∧ ∃ x, s.regs a = some x ∧ x < domain t ∧
      invoke d.code x = some (summary t x) ∧
      p (n+2) = returned (charged s) dst x (summary t x) := by
  obtain ⟨one,two⟩ := both_cuts live read
  dsimp only
  split
  · rename_i no
    rw [two,one,charge,arrived,if_pos no]
    exact ⟨rfl,rfl,rfl⟩
  rename_i yes
  have pay : point t d xs b k (beforePay ops + 1) =
      charged (point t d xs b k (beforePay ops)) := by
    rw [one,charge,arrived,if_neg yes]
    simp [charged,arrived]
  have clean := (protection ok hx b k (beforePay ops+2)).1
  rw [two,pay] at clean
  rw [two,pay]
  exact ⟨rfl,precondition ok _ (show (charged (point t d xs b k (beforePay ops))).phase = .live pc from arrived) _ _ _ clean⟩

end DirectCalls
