import ExpressionWasm.Grammar

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Functional.Wasm.Kind
open Functional.Wasm.Spec (pilot Types Labels context result local_label
  DeclarationsOK declarations_ok functionAt)

def resultType : Num → Functional.Wasm.Kind
  | .eq | .gtS => i32
  | _ => i64

def effect (ls a : Types) : Ins → Option Types
  | .basic i => BufferWasm.effect ls a i
  | .numeric o => match a with
    | i64::i64::rest => some (resultType o::rest)
    | _ => none
  | .unreachable => none

def checkCode (ls : Types) : Nat → Types → Code → Bool
  | d,a,.stop => d > 0 && a.isEmpty
  | d,a,.block b k | d,a,.loop b k =>
    a.isEmpty && checkCode ls (d+1) [] b && checkCode ls d [] k
  | d,a,.cond y n k =>
    a == [i32] && checkCode ls (d+1) [] y && checkCode ls (d+1) [] n && checkCode ls d [] k
  | d,a,.op i k =>
    match i with
    | .unreachable => a.isEmpty && k == .stop
    | .basic .ret => a == [i64] && k == .stop
    | .basic (.br x) => x < d && a.isEmpty && k == .stop
    | .basic (.brIf x) => x < d && a == [i32] && checkCode ls d [] k
    | j => match effect ls a j with
      | some b => checkCode ls d b k
      | none => false

def valid (b : Body) : Bool := checkCode ([i64,i64] ++ b.locals) 0 [] b.code

inductive Typed (ls : Types) (labs : Labels) : Ins → Types → Types → Prop where
  | old {i a b} : BufferWasm.Typed ls labs i a b → Typed ls labs (.basic i) a b
  | dead {a} : Typed ls labs .unreachable [] a
  | cmp {o} : o = Num.eq ∨ o = .gtS → Typed ls labs (.numeric o) [i64,i64] [i32]
  | binary {o} : o ≠ Num.eq ∧ o ≠ .gtS → Typed ls labs (.numeric o) [i64,i64] [i64]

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
  cases i with
  | basic i =>
    obtain ⟨p,x,y,t,u,v⟩ := BufferWasm.effect_ok (i := i) labs h
    exact ⟨p,x,y,.old t,u,v⟩
  | unreachable => contradiction
  | numeric o =>
    simp only [effect] at h
    split at h
    · rename_i rest
      injection h with hb
      subst b
      refine ⟨rest.reverse,[i64,i64],[resultType o],?_,by simp,by simp⟩
      cases o <;> first | exact .cmp (by decide) | exact .binary (by decide)
    contradiction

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
      exact .seq [] (.dead (a := result d)) .empty
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact .seq [] (.old (.old rfl .ret)) .empty
    · simp at h
      obtain ⟨⟨hi,rfl⟩,rfl⟩ := h
      exact .seq [] (.old (.old rfl (.br (local_label hi)))) .empty
    · simp at h
      obtain ⟨⟨hi,rfl⟩,hk⟩ := h
      exact .seq [] (.old (.old rfl (.brIf (local_label hi)))) (ik hk)
    · split at h
      · rename_i t he
        obtain ⟨base,args,results,ok,left,right⟩ := effect_ok (context d) he
        have ih := ik h
        rw [left]
        rw [right] at ih
        exact .seq base ok ih
      · contradiction

structure Validated (b : Body) : Prop where
  decl : DeclarationsOK pilot
  entry : functionAt pilot 8 = some ⟨[i64,i64],[i64]⟩
  debit : functionAt pilot 0 = some ⟨[i32],[]⟩
  alloc : functionAt pilot 4 = some ⟨[i32],[i32]⟩
  code : Derivation ([i64,i64] ++ b.locals) [[i64]] b.code [] [i64]

theorem validation {b} (h : valid b = true) : Validated b :=
  ⟨declarations_ok,rfl,rfl,rfl,checked_code (a := []) (d := 0) h⟩

set_option maxRecDepth 16384 in
theorem typed_tools (t : Guest) : valid (body t) = true := by cases t <;> decide +kernel


end ExpressionWasm
