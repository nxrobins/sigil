import DirectCalls.Substitute
import DirectCalls.Frames

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Tool Byte)
open CodecWasm (Code Body Image parse binary candidate payload valid complete enter
  machine beginAt callee)
open Functional.Wasm (Bytes)
open Replacement (agrees ResultOf)

def pureCode : Code → Bool
  | .stop => true
  | .cond a b c => pureCode a && pureCode b && pureCode c
  | .op i k =>
    match i with
    | .get _ | .set _ | .long _ | .add | .sub | .ltS | .geS | .leS | .eq | .ret
    | .unreachable => pureCode k
    | _ => false
  | _ => false

def answers (t : Tool) (f : Body) :=
  (List.range (domain t)).all fun x =>
    (complete 144 (enter f (CodecWasm.word x))).any
      fun z => decide (z.1 ≤ 144 ∧ z.2.toNat = summary t x)

theorem correct_body {t f} (ok : answers t f = true) : agrees t f := by
  intro x h
  have row := List.all_eq_true.mp ok x.toNat (List.mem_range.mpr h)
  rw [show CodecWasm.word x.toNat = x by
    rw [CodecWasm.word,BitVec.ofNat_toNat,BitVec.setWidth_eq]] at row
  cases e : complete 144 (enter f x) with
  | none => rw [e] at row; contradiction
  | some z =>
    rw [e] at row
    exact ⟨z.1,z.2,rfl,of_decide_eq_true row⟩

def admissible (t : Tool) (m : Image) :=
  decide (m.main = (candidate t).main) &&
  CodecWasm.bounded m.auxiliary && CodecWasm.bounded m.main && decide ((payload m).length < 16384) &&
  valid m && pureCode m.auxiliary.code && answers t m.auxiliary

-- Bind the entire proposed module as well as the active AIR dependency.
-- Even another correct implementation must have its own checked record.
structure Binding where
  deps : Ticket
  image : Bytes
deriving DecidableEq

def bind (t : Tool) (d : Definition) (raw : Bytes) : Binding :=
  ⟨snapshot [d] (entry t),raw⟩

def inspect (t : Tool) (d : Definition) (raw : Bytes) (saved : Binding) :=
  implementsLaw t d && decide (saved = bind t d raw) && (parse raw).any (admissible t)

structure Relinked (t : Tool) (d : Definition) (raw : Bytes) (saved : Binding)
    (m : Image) : Prop where
  exactRecord : saved = bind t d raw
  exactImage : raw = binary m
  decoded : parse raw = some m
  grammar : CodecWasm.Module m raw
  typed : CodecWasm.Validated m
  scalar : pureCode m.auxiliary.code = true
  sameEntry : m.main = (candidate t).main
  target : implementsLaw t d = true
  helper : agrees t m.auxiliary
  paired : ∀ x, x < domain t → ∃ k y, complete 144 (enter m.auxiliary (CodecWasm.word x)) =
    some (k,y) ∧ k ≤ 144 ∧ invoke d.code x = some y.toNat ∧
      Codec.Typed.helperEval (Codec.Typed.program t) x = some y.toNat
  startAt : ∀ xs b, beginAt m.main xs b = machine t xs b
  behavior : ∀ (xs : Array Byte), xs.size ≤ t.limit → ∀ b, ResultOf t xs b m.auxiliary

theorem rechecked {t d raw saved} (ok : inspect t d raw saved = true) :
    ∃ m, Relinked t d raw saved m := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lawEq,rfl⟩,yes⟩ := ok
  cases read : parse raw with
  | none => rw [read] at yes; contradiction
  | some m =>
    rw [read] at yes
    change admissible t m = true at yes
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨⟨⟨eq,f⟩,g⟩,size⟩,types⟩,scalar⟩,answer⟩ := yes
    have semantic := correct_body answer
    have full := (CodecWasm.parse_exact read).2
    refine ⟨m,rfl,full.symm,read,full ▸ CodecWasm.emitted m ⟨f,g,size⟩,
      CodecWasm.validation types,scalar,eq,lawEq,semantic,?_,fun xs b => by rw [eq]; rfl,
      fun _ hx b => Replacement.preserves hx semantic b⟩
    intro x lt
    have small : x < 2^64 := by unfold domain at lt; split at lt <;> omega
    have back : (CodecWasm.word x).toNat = x := Nat.mod_eq_of_lt small
    obtain ⟨k,y,yes,cap,correct⟩ := semantic (CodecWasm.word x) (by rwa [back])
    rw [back] at correct
    exact ⟨k,y,yes,cap,by rw [correct]; exact (responds lawEq lt).2.1,
      by rw [correct]; exact Codec.Typed.helper_result t x lt⟩

theorem refresh_image {t d raw saved} (ok : inspect t d raw saved = true) (e other) :
    inspect t e other saved = true ↔ e = d ∧ other = raw := by
  constructor
  · intro test
    obtain ⟨m,left⟩ := rechecked ok
    obtain ⟨n,right⟩ := rechecked test
    have eq := left.exactRecord.symm.trans right.exactRecord
    have same : d = e := by
      apply Classical.byContradiction
      intro ne
      have bad := stale_provider left.target right.target ne (entry t)
      have pinned : current [e] (entry t) (snapshot [d] (entry t)) = true :=
        decide_eq_true (congrArg Binding.deps eq)
      rw [bad] at pinned
      contradiction
    exact ⟨same.symm,congrArg Binding.image eq.symm⟩
  rintro ⟨rfl,rfl⟩
  exact ok

end DirectCalls
