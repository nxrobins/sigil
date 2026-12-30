import CodecTyped.DirectRun
import CodecTyped.Layouts

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Loops

def layout : Tool → Layout
  | .encode => l0
  | .streamEncode => l1
  | .decode => l2
  | .streamDecode => l3

theorem completeLayout (t : Tool) :
    (layout t).length = (entry t).blocks.length ∧
      validates (program t) (entry t).meter (layout t) = true := by
  cases t
  · exact ⟨rfl,graph0⟩
  · exact ⟨rfl,graph1⟩
  · exact ⟨rfl,graph2⟩
  exact ⟨rfl,graph3⟩

theorem connected (t : Tool) : Bridge t (layout t) :=
  bridge (completeLayout t).2

structure Schedule where
  fee : Nat
  ticks : Nat
  log : History
  initialized : Bytes

def encPlan (k : Kind) (xs : Array Byte) : Schedule :=
  ⟨cost k xs.size,clock k xs.size,history k xs,format xs.toList⟩

def decPlan (k : Kind) (xs : Array Byte) : Schedule :=
  ⟨Decoders.chargeDue k xs,Decoders.endTime k xs,Decoders.trace k xs,
    (Decoders.plan k xs).bytes⟩

def schedule : Tool → Array Byte → Schedule
  | .encode => encPlan .block
  | .streamEncode => encPlan .stream
  | .decode => decPlan .block
  | .streamDecode => decPlan .stream

def expected (t : Tool) (xs : Array Byte) (b : Nat) (p : Schedule) : Store :=
  ⟨xs,some (filled p.initialized (t.space xs.size)),b-p.fee,p.log⟩

def pointer (t : Tool) (xs : Array Byte) := packed xs (t.compute xs.toList).length

structure Endpoint (t : Tool) (xs : Array Byte) (b : Nat) (p : Schedule) : Prop where
  full : p.fee ≤ b →
    (∀ k, Closed (reached t xs b k) ↔ p.ticks ≤ k) ∧
    (reached t xs b p.ticks).phase = .done (pointer t xs) ∧
    (reached t xs b p.ticks).world = expected t xs b p
  short : b < p.fee →
    (reached t xs b p.ticks).phase = .exhausted ∧
    (reached t xs b p.ticks).world.credit = 0 ∧
    (reached t xs b p.ticks).world.log = .refused :: strip (p.fee-b) p.log
  visible : ∀ k i ys, readResult (cut (real t) (entry t).meter (reached t xs b k) i) = some ys ↔
    p.fee ≤ b ∧ p.ticks ≤ k ∧ ys = t.compute xs.toList

theorem encoder (a : Kind) {xs : Array Byte} (b : Nat) (hx : xs.size ≤ 4096) :
    Endpoint a.tool xs b (encPlan a xs) := by
  have h := encodes a xs b hx
  obtain ⟨len,room⟩ := sizes xs a
  constructor
  · intro paid
    obtain ⟨time,done,_,world⟩ := h.full paid
    refine ⟨time,?_,?_⟩
    · rw [pointer,h.algorithm,←len]
      exact done
    unfold expected
    rw [←room]
    exact world
  · intro low
    have z := h.short low
    exact ⟨z.stopped,z.credit,z.trace⟩
  intro k i ys
  rw [h.algorithm]
  exact h.exposed k i ys

theorem decoder (a : Kind) {xs : Array Byte} (b : Nat) (hx : xs.size ≤ 5464) :
    Endpoint (Decoders.tool a) xs b (decPlan a xs) := by
  have h := Decoders.decodes a xs b hx
  constructor
  · intro paid
    obtain ⟨res,time⟩ := h.full paid
    refine ⟨time,?_,res.state⟩
    rw [pointer,h.algorithm]
    exact res.done
  · intro low
    have z := h.short low
    exact ⟨z.stopped,z.credit,z.order⟩
  intro k i ys
  rw [h.algorithm]
  exact (h.safe k i).visible ys

theorem endpoint (t : Tool) {xs : Array Byte} (b : Nat) (hx : xs.size ≤ t.limit) :
    Endpoint t xs b (schedule t xs) := by
  cases t
  · exact encoder .block b hx
  · exact encoder .stream b hx
  · exact decoder .block b hx
  exact decoder .stream b hx

theorem returns_iff {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit)
    (b k n : Nat) (out : Store) :
    let p := schedule t xs
    Direct.resultAt t xs b k n out ↔
      p.fee ≤ b ∧ p.ticks ≤ k ∧ n = pointer t xs ∧ out = expected t xs b p := by
  rw [Direct.direct_air (connected t)]
  let p := schedule t xs
  have h := endpoint t b hx
  constructor
  · rintro ⟨phase,world⟩
    have closed : Closed (reached t xs b k) := by intro i; rw [phase]; simp
    have past : Closed (reached t xs b p.ticks) := by
      intro i
      by_cases ok : p.fee ≤ b
      · rw [(h.full ok).2.1]; simp
      have low : b < p.fee := by omega
      rw [(h.short low).1]; simp
    have eq : reached t xs b k = reached t xs b p.ticks := by
      rcases Nat.le_total k p.ticks with a|a
      · exact ((later a).stopped closed).symm
      exact (later a).stopped past
    rw [eq] at phase world
    by_cases ok : p.fee ≤ b
    · obtain ⟨clock,ptr,memory⟩ := h.full ok
      exact ⟨ok,(clock k).mp closed,Phase.done.inj (phase.symm.trans ptr),world.symm.trans memory⟩
    have low : b < p.fee := by omega
    rw [(h.short low).1] at phase
    contradiction
  rintro ⟨ok,late,rfl,rfl⟩
  obtain ⟨time,phase,world⟩ := h.full ok
  rw [(later late).stopped ((time _).mpr (Nat.le_refl _))]
  exact ⟨phase,world⟩

end Codec.Typed
