import CodecWasm.Extract
import CodecWasm.Order

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)
open Codec.Typed (schedule pointer expected endpoint)

def ceiling : Tool → Nat
  | .encode => 771 * 2738
  | .streamEncode => 196 * 16390
  | .decode => 360 * 28692
  | .streamDecode => 157 * 60109

theorem duration {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) :
    bound t xs ≤ ceiling t := by
  cases t <;> unfold bound ceiling <;> apply Nat.mul_le_mul_left
  · exact (Codec.Loops.encodes .block xs 0 hx).limits.1
  · exact (Codec.Loops.encodes .stream xs 0 hx).limits.1
  · exact (Codec.Decoders.decodes .block xs 0 hx).limits.1
  exact (Codec.Decoders.decodes .stream xs 0 hx).limits.1

def Contract (t : Tool) (xs : Array Byte) (b : Nat) (z : Result) (w : Store) : Prop :=
  let q := schedule t xs
  if q.fee ≤ b then
    z = .returned (word (pointer t xs)) ∧ extract w (word (pointer t xs)) =
      some (t.compute xs.toList) ∧ w = memory (expected t xs b q) ∧
      Codec.Typed.Direct.checkedAt t xs b q.ticks (pointer t xs) (expected t xs b q)
  else
    let spent := strip (q.fee-b) q.log
    z = .exhausted ∧ w.credit = 0 ∧ w.log = .refused::spent ∧
      w = memory ⟨xs,Codec.Loops.image (Codec.Loops.delta xs) spent,0,.refused::spent⟩ ∧
      ∀ k n out, ¬Codec.Typed.Direct.checkedAt t xs b k n out

theorem sameStore {v : Codec.Air.Store} {xs out b log}
    (a : v.input = xs) (o : v.output = out) (c : v.credit = b) (l : v.log = log) :
    v = ⟨xs,out,b,log⟩ := by cases v; simp_all

theorem outcome {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) {b n z w}
    (done : trace t xs b n = .halt z w) : Contract t xs b z w := by
  obtain ⟨rfl,rfl⟩ := unique hx done
  have final := endpoint t b hx
  have start := prepared hx b (schedule t xs).ticks 0
  rw [origin] at start
  have a : Allowed t xs b (stopAt t xs b).world := by
    have h := every_prefix t xs b (schedule t xs).ticks 0
    change Allowed t xs b (point t xs b (schedule t xs).ticks 0).world at h
    rw [origin] at h
    exact h
  dsimp only [Contract,finalResult,lastStore]
  split
  · rename_i ok
    obtain ⟨_,phase,world⟩ := final.full ok
    have visible : readResult (stopAt t xs b) = some (t.compute xs.toList) := by
      have h := (final.visible (schedule t xs).ticks 0 _).mpr ⟨ok,Nat.le_refl _,rfl⟩
      change readResult (point t xs b (schedule t xs).ticks 0) = _ at h
      rw [origin] at h
      exact h
    exact ⟨rfl,extract_ok phase visible start.2.1,congrArg memory world,
      (Codec.Typed.Direct.checked_iff ..).mpr ((Codec.Typed.returns_iff hx ..).mpr
        ⟨ok,Nat.le_refl _,rfl,rfl⟩)⟩
  rename_i bad
  have low : b < (schedule t xs).fee := by omega
  obtain ⟨_,credit,log⟩ := final.short low
  have eq := Codec.Typed.pairs ((Codec.Typed.connected t).steps xs b (schedule t xs).ticks)
  have out := (Codec.Typed.refusal hx low).2.2.2.2
  unfold Codec.Typed.atEnd at out
  rw [eq.world] at out
  refine ⟨rfl,credit,log,congrArg memory ?_,?_⟩
  · exact sameStore a.1 out credit log
  intro k n u derivation
  have paid := ((Codec.Typed.returns_iff hx ..).mp
    ((Codec.Typed.Direct.checked_iff ..).mp derivation)).1
  contradiction

theorem visible {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b : Nat)
    (ys : Codec.Bytes) :
    (∃ n, observe (trace t xs b n) = some ys) ↔
      (schedule t xs).fee ≤ b ∧ ys = t.compute xs.toList := by
  constructor
  · rintro ⟨n,found⟩
    cases h : trace t xs b n with
    | halt z w =>
      have res := outcome hx h
      rw [h] at found
      unfold Contract at res
      dsimp only at res
      split at res
      · rw [res.1,observe,res.2.1] at found
        exact ⟨‹_›,(Option.some.inj found).symm⟩
      rw [res.1] at found
      contradiction
    | _ => rw [h] at found; contradiction
  rintro ⟨paid,rfl⟩
  have halt := finite hx b (bound t xs) (Nat.le_refl _)
  have res := outcome hx halt
  simp only [Contract,if_pos paid] at res
  exact ⟨_,by rw [halt,res.1,observe,res.2.1]⟩

end CodecWasm
