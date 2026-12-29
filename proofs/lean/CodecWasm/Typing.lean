import CodecWasm.Grammar

namespace CodecWasm
open Functional.Wasm (Kind stackStep Signature)
open Functional.Wasm.Kind
open Functional.Wasm.Spec (pilot Types Labels InstrOK context result local_label stack_sound)

def lookup (i : Nat) : Option Signature := do
  let index ← (pilot.imports.map (·.2.2) ++ [8,9])[i]?
  types[index]?

-- Reuse the original module's typing rules only for non-call instructions.
-- The signatures of defined functions have changed.
def baseIns (i : Ins) : Option Functional.Wasm.Inst := match i with
  | .call _ => none
  | _ => common i

-- The stack checker keeps the top at the head. The typing relation
-- below uses the opposite order and an explicit frame.
def effect (ls a : Types) (i : Ins) : Option Types :=
  match i,a with
  | .store8,i64::i32::rest => some rest
  | .sub,i64::i64::rest => some (i64::rest)
  | .divS,i64::i64::rest => some (i64::rest)
  | .gtS,i64::i64::rest => some (i32::rest)
  | .geS,i64::i64::rest | .leS,i64::i64::rest => some (i32::rest)
  | .call 0,i32::rest => some rest
  | .call 4,i32::rest => some (i32::rest)
  | .call 8,i64::rest => some (i64::rest)
  | _,_ => (baseIns i).bind (stackStep ls a)

def checkCode (ls : Types) : Nat → Types → Code → Bool
  | d,a,.stop => d > 0 && a.isEmpty
  | d,a,.block b k | d,a,.loop b k =>
    a.isEmpty && checkCode ls (d+1) [] b && checkCode ls d [] k
  | d,a,.cond y n k =>
    a == [i32] && checkCode ls (d+1) [] y && checkCode ls (d+1) [] n && checkCode ls d [] k
  | d,a,.op i k =>
    match i with
    | .unreachable => a.isEmpty && k == .stop
    | .ret => a == [i64] && k == .stop
    | .br x => x < d && a.isEmpty && k == .stop
    | .brIf x => x < d && a == [i32] && checkCode ls d [] k
    | j => match effect ls a j with
      | some b => checkCode ls d b k
      | none => false

def valid (m : Image) : Bool :=
  checkCode (i64::m.auxiliary.locals) 0 [] m.auxiliary.code &&
    checkCode (i64::i64::m.main.locals) 0 [] m.main.code

inductive Typed (ls : Types) (labs : Labels) : Ins → Types → Types → Prop where
  | old {i j a b} : baseIns i = some j → InstrOK pilot ls labs j a b → Typed ls labs i a b
  | dead {out} : Typed ls labs .unreachable [] out
  | call {x t} : lookup x = some t → Typed ls labs (.call x) t.args t.results
  | div : Typed ls labs .divS [i64,i64] [i64]
  | gt : Typed ls labs .gtS [i64,i64] [i32]
  | sub : Typed ls labs .sub [i64,i64] [i64]
  | le : Typed ls labs .leS [i64,i64] [i32]
  | ge : Typed ls labs .geS [i64,i64] [i32]
  | store : 2^0 ≤ 8/8 ∧ 0 < 2^32 → Typed ls labs .store8 [i32,i64] []

inductive Derivation (ls : Types) : Labels → Code → Types → Types → Prop where
  | empty {labs a} : Derivation ls labs .stop a a
  | seq {labs i k a b r} (base : Types) :
      Typed ls labs i a b → Derivation ls labs k (base ++ b) r →
      Derivation ls labs (.op i k) (base ++ a) r
  | block {labs b k r} :
      Derivation ls ([]::labs) b [] [] → Derivation ls labs k [] r →
      Derivation ls labs (.block b k) [] r
  | loop {labs b k r} :
      Derivation ls ([]::labs) b [] [] → Derivation ls labs k [] r →
      Derivation ls labs (.loop b k) [] r
  | cond {labs t f k r} :
      Derivation ls ([]::labs) t [] [] → Derivation ls ([]::labs) f [] [] →
      Derivation ls labs k [] r → Derivation ls labs (.cond t f k) [i32] r

theorem effect_ok {ls a b i} (labs : Labels) (h : effect ls a i = some b) :
    ∃ base args results, Typed ls labs i args results ∧
      a.reverse = base ++ args ∧ b.reverse = base ++ results := by
  unfold effect at h
  split at h
  all_goals try
    injection h with hb
    subst b
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    first
    | exact ⟨_,_,_,.store (by decide),rfl,by simp⟩
    | exact ⟨_,_,_,.sub,rfl,rfl⟩
    | exact ⟨_,_,_,.ge,rfl,rfl⟩
    | exact ⟨_,_,_,.le,rfl,rfl⟩
    | exact ⟨_,_,_,.div,rfl,rfl⟩
    | exact ⟨_,_,_,.gt,rfl,rfl⟩
    | exact ⟨_,_,_,.call (t := ⟨[i32],[]⟩) rfl,rfl,by simp⟩
    | exact ⟨_,_,_,.call (t := ⟨[i32],[i32]⟩) rfl,rfl,rfl⟩
    | exact ⟨_,_,_,.call (t := ⟨[i64],[i64]⟩) rfl,rfl,rfl⟩
  cases eq : baseIns i with
  | none => simp [eq] at h
  | some j =>
    rw [eq] at h
    obtain ⟨base,args,results,ok,left,right⟩ := stack_sound (i := j) labs h
    exact ⟨base,args,results,.old eq ok,left,right⟩

theorem checked_code {ls a d c} (h : checkCode ls d a c = true) :
    Derivation ls (context d) c a.reverse (result d) := by
  induction c generalizing d a with
  | stop =>
    simp [checkCode] at h
    simp [result,Nat.ne_of_gt h.1,h.2]
    exact .empty
  | block b k ib ik =>
    simp [checkCode] at h
    obtain ⟨⟨rfl,hb⟩,hk⟩ := h
    exact .block (ib hb) (ik hk)
  | loop b k ib ik =>
    simp [checkCode] at h
    obtain ⟨⟨rfl,hb⟩,hk⟩ := h
    exact .loop (ib hb) (ik hk)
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
      exact .seq [] (.old rfl .ret) .empty
    · simp at h
      obtain ⟨⟨hi,rfl⟩,rfl⟩ := h
      exact .seq [] (.old rfl (.br (local_label hi))) .empty
    · simp at h
      obtain ⟨⟨hi,rfl⟩,hk⟩ := h
      exact .seq [] (.old rfl (.brIf (local_label hi))) (ik hk)
    · split at h
      · rename_i t he
        obtain ⟨base,args,results,ok,left,right⟩ := effect_ok (context d) he
        have ih := ik h
        rw [left]
        rw [right] at ih
        exact .seq base ok ih
      · contradiction

structure Validated (m : Image) : Prop where
  imports : ∀ i ∈ pilot.imports, i.2.2 < types.length
  memory : 1 ≤ 2^(32-16)
  table : 2 ≤ 2^32-1
  initial : 1024 < 2^32
  elements : ∀ i ∈ [8,9], (lookup i).isSome
  names : (exports.map Prod.fst).Nodup
  entry : lookup 9 = some ⟨[i64,i64],[i64]⟩
  helper : lookup 8 = some ⟨[i64],[i64]⟩
  debit : lookup 0 = some ⟨[i32],[]⟩
  alloc : lookup 4 = some ⟨[i32],[i32]⟩
  helperCode : Derivation (i64::m.auxiliary.locals) [[i64]] m.auxiliary.code [] [i64]
  entryCode : Derivation (i64::i64::m.main.locals) [[i64]] m.main.code [] [i64]

theorem validation {m} (h : valid m = true) : Validated m := by
  have both := Bool.and_eq_true_iff.mp h
  exact ⟨by decide +kernel,by decide,by decide,by decide,by decide +kernel,by decide +kernel,
    rfl,rfl,rfl,rfl,checked_code (a := []) (d := 0) both.1,checked_code (a := []) (d := 0) both.2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem typed_tools (t : Codec.Tool) : valid (candidate t) = true := by cases t <;> decide +kernel

end CodecWasm
