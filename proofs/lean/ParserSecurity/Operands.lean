import ResultWasm.Safety

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Inspect the opcode and real stack before the instruction, including a
-- call which will be refused. The full control state is retained separately.
inductive Request where
  | localOp
  | call (index : Nat) (operands : List Nat)
  | load (address width : Nat)
  | store (address : Nat) (data : List Nat)
  | malformed
  deriving DecidableEq, Repr

def operand : Atom → List Nat → Request
  | .call i,args => .call i args
  | .read,p::_ => .load p 1
  | .tag,p::_ => .load p 4
  | .field _,p::_ => .load (p+4) 8
  | .putTag,t::p::_ => .store p (little 4 t)
  | .putField,x::p::_ => .store (p+4) (little 8 x)
  | .write,x::p::_ => .store p [x%256]
  | .read,_ | .tag,_ | .field _,_ | .putTag,_ | .putField,_ | .write,_ | .dead,_ => .malformed
  | _,_ => .localOp

def request : State → Request
  | .live ⟨.step i _,_,_,vs⟩ _ _ => operand i vs
  | .live .. => .localOp
  | _ => .malformed

-- This relation lists every possible side effect, using the effective
-- address after the instruction's static offset. Arguments are top first.
inductive Source (o : Order) (xs : Input) (a : Arena) : Request → Signal → Prop
  | silent : Source o xs a .localOp .quiet
  | guest {i args r} : resolve o i = some r → args.length = r.sig.args.length →
      Source o xs a (.call i args) .quiet
  | debit : Source o xs a (.call 0 [1]) .pay
  | allocate {n} : (n = 12 ∨ n = 1) → a.sealed → a.bump + n ≤ 65536 →
      Source o xs a (.call 4 [n]) (.alloc n)
  | input {p x} : 1024 ≤ p → xs[p-1024]? = some x →
      Source o xs a (.load p 1) (.read (p-1024) x.val)
  | tag {t x} : a.slot = .complete t x → unpack ((bytes (.record t x)).take 4) = t →
      Source o xs a (.load a.ptr 4) (.tag t)
  | field {t x} : a.slot = .complete t x → unpack ((bytes (.record t x)).drop 4) = x →
      Source o xs a (.load (a.ptr+4) 8) (.field x)
  | putTag {t} : a.slot = .reserved → t < 2^32 →
      Source o xs a (.store a.ptr (little 4 t)) (.putTag t)
  | putField {t x} : a.slot = .tagged t → x < 2^64 →
      Source o xs a (.store (a.ptr+4) (little 8 x)) (.putField x)
  | write {x} : a.slot = .single → x < 256 →
      Source o xs a (.store a.ptr [x]) (.write x)

def Enforces (o : Order) (xs : Input) (a : Arena) (r : Request) : Option Proposal → Prop
  | none => True
  | some p => Allowed p.conditions → Source o xs a r p.signal

theorem invocation (o v xs i k rest a) :
    Enforces o xs a (.call i k.stack) (ResultWasm.invoke o v i k rest a) := by
  unfold ResultWasm.invoke
  split
  · rename_i h
    rw [h]
    exact fun _ => .debit
  · rename_i n h
    rw [h]
    split <;> simp only [Option.bind_eq_bind,Option.bind,move,Enforces]
    all_goals first
      | trivial
      | exact fun ok => .allocate (by simp) (ok _ (by simp)) (ok _ (by simp))
  · rename_i j _ _ _ _
    cases h : resolve o j with
    | none => simp [Enforces]
    | some r =>
      simp only [Option.bind_eq_bind,Option.bind]
      by_cases ok : k.stack.length = r.sig.args.length
      · simp only [guard,ok,if_true]
        exact fun _ => Source.guest h ok
      · simp only [guard,if_neg ok]
        trivial

theorem instruction (o v xs i k rest a) :
    Enforces o xs a (operand i k.stack) (performAtom o v xs i k rest a) := by
  unfold performAtom
  dsimp only
  split
  all_goals first
    | exact invocation ..
    | exact fun _ => .silent
    | exact True.intro
    | skip
  all_goals try simp only [Option.bind_eq_bind,Option.bind]
  all_goals split <;> first | trivial | skip
  all_goals
    simp only [move,Enforces,Allowed,List.forall_mem_cons,
      show (∀ p ∈ ([] : List Prop),p) ↔ True by simp,and_true]
    intro ok
  all_goals simp only [operand, *]
  · exact .input ok.1 (by assumption)
  · exact .putTag (by assumption) ok.2
  · exact .putField (by assumption) ok.2
  · exact .write (by assumption) (Nat.mod_lt _ (by decide))
  · exact .tag (by assumption) ok.2
  · exact .field (by assumption) ok.2
  all_goals exact .silent

theorem source {o v xs s e t} (step : Step o v xs s e t) :
    Source o xs s.arena (request s) e := by
  have valid : Enforces o xs s.arena (request s) (propose o v xs s) := by
    cases s with
    | initialized | returned => trivial
    | live f rest a =>
      rcases f with ⟨pc,l,r,vs⟩
      cases pc with
      | step => exact instruction ..
      | block => exact fun _ => .silent
      | done => cases l <;> first | exact fun _ => .silent | trivial
      | branch | whenTrue =>
        simp only [State.arena,propose,choose,request]
        split <;> first | exact fun _ => .silent | trivial
  cases step with
  | intro eq ok =>
    rw [eq] at valid
    exact valid ok

end ParserSecurity
