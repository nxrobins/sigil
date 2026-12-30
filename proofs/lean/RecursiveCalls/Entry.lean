import RecursiveCalls.Typed

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Bytes Byte)

def mainFn : Fn :=
  ⟨[0,0,1,0,0,0,0,0,0,0,0],
   [⟨[.lit 3 0,.bin .eq 2 1 3],.branch 2 1 2 0⟩,
    ⟨[.lit 5 4294967296,.bin .mul 4 0 5],.ret 4⟩,
    ⟨[.load 6 0,.lit 9 4294967296,.bin .mul 8 0 9,.call 10 0 6,
      .bin .add 7 8 10],.ret 7⟩]⟩

def returnReg (i : Nat) (r : Regs) : Plan :=
  match r i with
  | none => .bad
  | some v => .ret v

-- The two possible leaves each return once. A leaf may start with
-- one guarded byte load. Pure entry tests may not call or touch memory.
def leaf (f : Fn) (pc : Nat) (r : Regs) : Request :=
  match f.blocks[pc]? with
  | some ⟨.load dst p :: rest,.ret i⟩ =>
    match r p with
    | none => .finish .bad
    | some ptr => .read ptr fun v => actions rest (put r dst v) (returnReg i)
  | some ⟨ops,.ret i⟩ => .finish (actions ops r (returnReg i))
  | _ => .finish .bad

def mainBody (f : Fn) (n : Nat) : Request :=
  let r := put (put (fun _ => none) 0 1024) 1 n
  match (f.blocks[0]? : Option Block) with
  | some ⟨ops,.branch test a b _⟩ =>
    match ops.foldlM evaluate r with
    | some s =>
      match s test with
      | some v => leaf f (if v == 0 then b else a) s
      | none => .finish .bad
    | none => .finish .bad
  | _ => .finish .bad

def fromSyntax (n : Nat) := typedMain.run (put (put (fun _ => none) 1 1024) 2 n)

def fromPaid (f : Fn) (n : Nat) :=
  match parseFn f with
  | some unpaid => mainBody unpaid n
  | none => Request.finish .bad

def offset := 1024 * 4294967296

def packResult (y : Nat) : Plan :=
  if offset + y < 2^63 then .ret (offset + y) else .bad

def request (n : Nat) :=
  if n = 0 then Request.finish (.ret offset)
  else .read 1024 fun x => .ask 0 x packResult

theorem typed_main {n} (h : n ≤ 4096) : fromSyntax n = request n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : n+1 < 2^63 := by omega
    simp [fromSyntax,typedMain,Branch.run,Expr.eval,compute,guard,put,h1,packed,request]
    congr 1
    funext x
    congr 1
    funext v
    unfold packResult offset
    simp only [Nat.reducePow,Nat.reduceMul]
    by_cases val : v < 9223372036854775808 <;>
      by_cases sum : 4398046511104 + v < 9223372036854775808 <;>
      simp only [val,sum,↓reduceIte] <;> first | rfl | omega

theorem air_main {n} (h : n ≤ 4096) : mainBody mainFn n = request n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : n+1 < 2^63 := by omega
    simp [mainBody,mainFn,request,leaf,actions,returnReg,put,evaluate,compute,guard,h1]
    congr 1
    funext x
    congr 1
    funext v
    unfold packResult offset
    simp only [Nat.reducePow,Nat.reduceMul]
    by_cases val : v < 9223372036854775808 <;>
      by_cases sum : 4398046511104 + v < 9223372036854775808 <;>
      simp only [val,sum,↓reduceIte] <;> first | rfl | omega

theorem paid_main {n} (h : n ≤ 4096) : fromPaid mainFn.meter n = request n := by
  have checked : parseFn mainFn.meter = some mainFn := by decide +kernel
  rw [fromPaid,checked]
  exact air_main h
end RecursiveCalls
