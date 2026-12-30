import BufferWasm.Grammar

namespace BufferWasm
open Functional.Wasm (Kind stackStep)
open Functional.Wasm.Kind
open Functional.Wasm.Spec (pilot Types Labels InstrOK context result local_label stack_sound
  DeclarationsOK declarations_ok functionAt)

-- The stack checker keeps the top at the head. The typing relation
-- below uses the opposite order and an explicit frame.
def effect (ls a : Types) (i : Ins) : Option Types :=
  match i,a with
  | .store8,i64::i32::rest => some rest
  | .sub,i64::i64::rest => some (i64::rest)
  | .geS,i64::i64::rest | .leS,i64::i64::rest => some (i32::rest)
  | .call 4,i32::rest => some (i32::rest)
  | _,_ => (common i).bind (stackStep ls a)

def checkCode (ls : Types) : Nat → Types → Code → Bool
  | d,a,.stop => d > 0 && a.isEmpty
  | d,a,.block b k | d,a,.loop b k =>
    a.isEmpty && checkCode ls (d+1) [] b && checkCode ls d [] k
  | d,a,.cond y n k =>
    a == [i32] && checkCode ls (d+1) [] y && checkCode ls (d+1) [] n && checkCode ls d [] k
  | d,a,.op i k =>
    match i with
    | .ret => a == [i64] && k == .stop
    | .br x => x < d && a.isEmpty && k == .stop
    | .brIf x => x < d && a == [i32] && checkCode ls d [] k
    | j => match effect ls a j with
      | some b => checkCode ls d b k
      | none => false

def valid (b : Body) : Bool := checkCode ([i64,i64] ++ b.locals) 0 [] b.code

inductive Typed (ls : Types) (labs : Labels) : Ins → Types → Types → Prop where
  | old {i j a b} : common i = some j → InstrOK pilot ls labs j a b → Typed ls labs i a b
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
    | exact ⟨_,_,_,.old rfl (.call (t := ⟨[i32],[i32]⟩) rfl),rfl,rfl⟩
  cases eq : common i with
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

structure Validated (b : Body) : Prop where
  decl : DeclarationsOK pilot
  entry : functionAt pilot 8 = some ⟨[i64,i64],[i64]⟩
  debit : functionAt pilot 0 = some ⟨[i32],[]⟩
  alloc : functionAt pilot 4 = some ⟨[i32],[i32]⟩
  code : Derivation ([i64,i64] ++ b.locals) [[i64]] b.code [] [i64]

theorem validation {b} (h : valid b = true) : Validated b :=
  ⟨declarations_ok,rfl,rfl,rfl,checked_code (a := []) (d := 0) h⟩

set_option maxRecDepth 16384 in
theorem typed_tools (t : BufferCore.Tool) : valid (body t) = true := by cases t <;> decide +kernel

end BufferWasm
