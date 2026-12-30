import DirectCalls.Pairs
import DirectCalls.Payment
import DirectCalls.Example

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Tool Byte)
open CodecWasm (parse callee binary candidate Request bindEntry expected beginAt observe walk)
open Functional.Wasm (Bytes)
open Codec.Typed (schedule Observed)

-- A relation on research records. Neither argument is an authorization.
-- A third-party result must come from the decoded module, the selected
-- entry and the actual modeled transition system.
def visible (t : Tool) (d : Definition) (raw : Bytes) (saved : Binding)
    (q : Request) (xs : Array Byte) (b : Nat) (ys : Codec.Bytes) : Prop :=
  inspect t d raw saved = true ∧ bindEntry q = true ∧ xs.size ≤ t.limit ∧
  ∃ m, parse raw = some m ∧ ∃ n,
    observe (walk m.auxiliary n (beginAt m.main xs b)) = some ys

theorem visible_iff (t d raw saved q xs b ys) :
    visible t d raw saved q xs b ys ↔
    inspect t d raw saved = true ∧ q = expected ∧ xs.size ≤ t.limit ∧
      (schedule t xs).fee ≤ b ∧ ys = t.compute xs.toList := by
  unfold visible
  rw [CodecWasm.bound_iff]
  constructor
  · rintro ⟨ok,rfl,hx,m,seen,h⟩
    obtain ⟨a,r⟩ := rechecked ok
    rw [r.decoded] at seen
    cases seen
    rw [r.startAt] at h
    exact ⟨ok,rfl,hx,((r.behavior xs hx b).visible ys).mp h⟩
  rintro ⟨ok,rfl,hx,res⟩
  obtain ⟨m,r⟩ := rechecked ok
  refine ⟨ok,rfl,hx,m,r.decoded,?_⟩
  rw [r.startAt]
  exact ((r.behavior xs hx b).visible ys).mpr res

theorem invalid_binding {t d raw saved} (ok : inspect t d raw saved = true)
    {e other} (changed : e ≠ d ∨ other ≠ raw) (q xs b ys) :
    ¬visible t e other saved q xs b ys := by
  rintro ⟨valid,_⟩
  obtain ⟨rfl,rfl⟩ := (refresh_image ok e other).mp valid
  simp at changed

theorem different_entry {t v : Tool} (h : (candidate t).main = (candidate v).main) : t = v := by
  cases t <;> cases v <;> first | rfl | revert h; decide +kernel

theorem all_stale {t u : Tool} (ne : t ≠ u) (v q xs b) :
    CodecWasm.launch v (binary (mix t u)) q xs b = none := by
  apply CodecWasm.nonmatching
  intro eq
  have parsedPair := parsed t u
  rw [eq,CodecWasm.round_trip] at parsedPair
  have eqMain := congrArg CodecWasm.Image.main (Option.some.inj parsedPair)
  have same : v = t := different_entry eqMain
  subst v
  exact distinct ne eq

theorem entry_unique {t u : Tool} (eq : entry t = entry u) : t = u := by
  have a := congrArg (fun f => (refs f).length) eq
  simp only [sites,List.length_replicate] at a
  cases t <;> cases u <;> first | rfl | contradiction

theorem reselect {t d raw saved} (ok : inspect t d raw saved = true) (u e other) :
    inspect u e other saved = true ↔ u = t ∧ e = d ∧ other = raw := by
  constructor
  · intro test
    obtain ⟨_,a⟩ := rechecked ok
    obtain ⟨_,b⟩ := rechecked test
    have same : entry u = entry t := congrArg (fun v => v.deps.client)
      (b.exactRecord.symm.trans a.exactRecord)
    have h := entry_unique same
    subst u
    exact ⟨rfl,(refresh_image ok e other).mp test⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ok

theorem law_iff (t u : Tool) :
    implementsLaw t (provider u) = true ↔ t.encoder = u.encoder := by
  refine ⟨?_,fun h => compatible h⟩
  intro good
  have same := (of_decide_eq_true (Bool.and_eq_true_iff.mp good).1).1
  have length := congrArg List.length same
  simp [provider,law,domain] at length
  cases t <;> cases u <;> first | rfl | contradiction

theorem independent (t u v : Tool) :
    let raw := binary (mix t v)
    inspect t (provider u) raw (bind t (provider u) raw) = true ↔
      t.encoder = u.encoder ∧ t.encoder = v.encoder := by
  simp only [inspect,parsed,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,
    and_true,correct_pair,law_iff]

structure Study (t : Tool) (c : Observed) (raw : Bytes) : Prop where
  original : CodecWasm.Verified t c raw
  unchanged : inspect t (provider t) raw (bind t (provider t) raw) = true
  replacing : ∀ u, t.encoder = Tool.encoder u →
    let bytes := binary (mix t u)
    Relinked t (provider u) bytes (bind t (provider u) bytes) (mix t u)
  stale : ∀ u, t ≠ u → ∀ v q xs b, CodecWasm.launch v (binary (mix t u)) q xs b = none
  lifts : ∀ d other saved, inspect t d other saved = true →
    ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b k i,
      Codec.Typed.Same (Codec.Typed.observe t xs b k i) (point t d xs b k i) ∧
      Allowed t xs b (point t d xs b k i).world
  results : ∀ d other saved, inspect t d other saved = true →
    ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b ys,
      visible t d other saved expected xs b ys ↔
      ∃ k i, readResult (point t d xs b k i) = some ys

theorem study {t c raw} (ok : CodecWasm.accepts t c raw = true) : Study t c raw := by
  have earlier := CodecWasm.sound ok
  refine ⟨earlier,?_,fun _ => checked_pair,fun _ => all_stale,?_,?_⟩
  · rw [earlier.exactBytes]
    exact (fresh_pair t t).mpr rfl
  · intro d other saved test xs hx b k i
    obtain ⟨_,m⟩ := rechecked test
    have h := protection m.target hx b k i
    exact ⟨h.2.2.2.1,h.2.2.1⟩
  intro d other saved test xs hx b ys
  obtain ⟨_,m⟩ := rechecked test
  rw [visible_iff]
  constructor
  · rintro ⟨_,_,_,fee,ans⟩
    exact ⟨(schedule t xs).ticks,0,
      ((protection m.target hx b _ _).2.2.2.2 ys).mpr ⟨fee,Nat.le_refl _,ans⟩⟩
  rintro ⟨k,i,res⟩
  obtain ⟨fee,_,ans⟩ := ((protection m.target hx b k i).2.2.2.2 ys).mp res
  exact ⟨test,rfl,hx,fee,ans⟩

end DirectCalls
