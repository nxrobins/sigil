import RecursiveWasm.Grammar

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Functional.Wasm (Kind Signature stackStep)
open Functional.Wasm.Kind
open Functional.Wasm.Spec (pilot Types Labels InstrOK context result stack_sound)

-- Defined functions and imports use this module's actual type indices.
def signature (i : Nat) : Option Signature := do
  signatures[(← (pilot.imports.map (·.2.2) ++ [8,9,10])[i]?)]?

def scalar : Ins → Option Functional.Wasm.Inst
  | .call .. | .br .. | .brIf .. => none
  | i => common i

def effect (ls a : Types) (i : Ins) : Option Types :=
  match i,a with
  | .sub,i64::i64::rest => some (i64::rest)
  | .call 0,i32::rest => some rest
  | .call 8,i64::rest => some (i64::rest)
  | .call 9,i64::rest => some (i64::rest)
  | _,_ => (scalar i).bind (stackStep ls a)

inductive Rule (ls : Types) (labs : Labels) : Ins → Types → Types → Prop where
  | shared {i j a b} : scalar i = some j → InstrOK pilot ls labs j a b → Rule ls labs i a b
  | dead {out} : Rule ls labs .unreachable [] out
  | call {x t} : signature x = some t → Rule ls labs (.call x) t.args t.results
  | sub : Rule ls labs .sub [i64,i64] [i64]

inductive Typed (ls : Types) : Labels → Code → Types → Types → Prop where
  | empty {labs a} : Typed ls labs .stop a a
  | seq {labs i k a b r} (base : Types) :
      Rule ls labs i a b → Typed ls labs k (base ++ b) r →
      Typed ls labs (.op i k) (base ++ a) r
  | cond {labs t f k r} :
      Typed ls ([]::labs) t [] [] → Typed ls ([]::labs) f [] [] →
      Typed ls labs k [] r → Typed ls labs (.cond t f k) [i32] r

theorem stack_ok {ls a b i} (labs : Labels) (h : effect ls a i = some b) :
    ∃ base args results, Rule ls labs i args results ∧
      a.reverse = base ++ args ∧ b.reverse = base ++ results := by
  unfold effect at h
  split at h
  all_goals try
    injection h with hb
    subst b
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    first
    | exact ⟨_,_,_,.sub,rfl,rfl⟩
    | exact ⟨_,_,_,.call (t := ⟨[i32],[]⟩) rfl,rfl,by simp⟩
    | exact ⟨_,_,_,.call (t := helperType) rfl,rfl,rfl⟩
  cases eq : scalar i with
  | none => simp [eq] at h
  | some j =>
    rw [eq] at h
    obtain ⟨base,args,results,ok,left,right⟩ := stack_sound (i := j) labs h
    exact ⟨base,args,results,.shared eq ok,left,right⟩

def checkCode (ls : Types) : Nat → Types → Code → Bool
  | d,a,.stop => d > 0 && a.isEmpty
  | _,_,.block .. | _,_,.loop .. => false
  | d,a,.cond y n k =>
    a == [i32] && checkCode ls (d+1) [] y && checkCode ls (d+1) [] n && checkCode ls d [] k
  | d,a,.op i k =>
    match i with
    | .unreachable => a.isEmpty && k == .stop
    | .ret => a == [i64] && k == .stop
    | j => match effect ls a j with
      | some b => checkCode ls d b k
      | none => false

theorem stack_types {ls a d c} (h : checkCode ls d a c = true) :
    Typed ls (context d) c a.reverse (result d) := by
  induction c generalizing d a with
  | stop =>
    simp [checkCode] at h
    simp [result,Nat.ne_of_gt h.1,h.2]
    exact .empty
  | block | loop => contradiction
  | cond y n k iy no ik =>
    simp [checkCode] at h
    obtain ⟨⟨⟨rfl,hy⟩,hn⟩,hk⟩ := h
    exact .cond (iy hy) (no hn) (ik hk)
  | op i k ik =>
    unfold checkCode at h
    split at h
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact .seq [] .dead .empty
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact .seq [] (.shared rfl .ret) .empty
    · split at h
      · rename_i t he
        obtain ⟨base,args,results,ok,left,right⟩ := stack_ok (context d) he
        have ih := ik h
        rw [left]
        rw [right] at ih
        exact .seq base ok ih
      · contradiction

def valid (m : Module) :=
  checkCode (i64::m.even.locals) 0 [] m.even.code &&
  checkCode (i64::m.odd.locals) 0 [] m.odd.code &&
  checkCode (i64::i64::m.main.locals) 0 [] m.main.code

structure Validated (m : Module) : Prop where
  imports : ∀ i ∈ pilot.imports, i.2.2 < signatures.length
  memory : 1 ≤ 2^(32-16)
  table : 3 ≤ 2^32-1
  initial : 1024 < 2^32
  elements : ∀ i ∈ [8,9,10], (signature i).isSome
  names : (exports.map Prod.fst).Nodup
  entry : signature 10 = some ⟨[i64,i64],[i64]⟩
  even : signature 8 = some helperType
  odd : signature 9 = some helperType
  debit : signature 0 = some ⟨[i32],[]⟩
  evenCode : Typed (i64::m.even.locals) [[i64]] m.even.code [] [i64]
  oddCode : Typed (i64::m.odd.locals) [[i64]] m.odd.code [] [i64]
  entryCode : Typed (i64::i64::m.main.locals) [[i64]] m.main.code [] [i64]

theorem validation {m} (h : valid m = true) : Validated m := by
  simp only [valid,Bool.and_eq_true] at h
  exact ⟨by decide +kernel,by decide,by decide,by decide,by decide +kernel,by decide +kernel,
    rfl,rfl,rfl,rfl,stack_types (a := []) (d := 0) h.1.1,stack_types (a := []) (d := 0) h.1.2,
    stack_types (a := []) (d := 0) h.2⟩

theorem guest_valid : valid fromAIR = true := by decide +kernel

end RecursiveWasm
