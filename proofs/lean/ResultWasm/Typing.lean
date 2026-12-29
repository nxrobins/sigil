import ResultWasm.Grammar
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Functional.Wasm.Kind

abbrev Stack := List Kind

-- Exact operand rows, top first. In this fragment no values below a
-- control label or a function's arguments need to be carried across it.
def effect (o : Order) (regs : Stack) : Atom → Stack → Option Stack
  | .get i, s => (regs[i]?).map (· :: s)
  | .set i, x::s => if regs[i]? = some x then some s else none
  | .i32 _, s => some (i32::s)
  | .i64 _, s => some (i64::s)
  | .add, i64::i64::s | .sub, i64::i64::s | .mul, i64::i64::s => some (i64::s)
  | .lt, i64::i64::s | .gt, i64::i64::s | .eq32, i32::i32::s => some (i32::s)
  | .eqz, i32::s | .wrap, i64::s | .read, i32::s | .tag, i32::s => some (i32::s)
  | .extend, i32::s | .field _, i32::s => some (i64::s)
  | .write, i64::i32::s | .putField, i64::i32::s | .putTag, i32::i32::s => some s
  | .call i, s => do
    guard (i = 0 ∨ i = 4 ∨ 8 ≤ i)
    let t ← (signatures o)[i]?
    guard (s = t.args.reverse)
    return t.results.reverse
  | _,_ => none

def checks (o : Order) (regs result : Stack) : Script → Stack → Nat → Bool
  | .done,s,d => decide (0 < d ∧ s = [])
  | .step .ret k,s,_ => decide (s = result ∧ k = .done)
  | .step .dead k,s,_ => decide (s = [] ∧ k = .done)
  | .step .exitBlock k,s,d => decide (s = [] ∧ 0 < d ∧ k = .done)
  | .step i k,s,d =>
    match effect o regs i s with
    | none => false
    | some s' => decide (s'.length ≤ 2) && checks o regs result k s' d
  | .block b k,s,d =>
    decide (s = []) && checks o regs result b [] (d+1) && checks o regs result k [] d
  | .branch y n k,s,d =>
    decide (s = [i32]) && checks o regs result y [] (d+1) &&
      checks o regs result n [] (d+1) && checks o regs result k [] d
  | .whenTrue y k,s,d =>
    decide (s = [i32]) && checks o regs result y [] (d+1) && checks o regs result k [] d

def calls : Script → List Nat
  | .done => []
  | .step (.call i) k => i :: calls k
  | .step _ k => calls k
  | .block b k | .whenTrue b k => calls b ++ calls k
  | .branch y n k => calls y ++ calls n ++ calls k

def callList (o : Order) : Role → List Nat
  | .init | .identity => []
  | .digit => [0,4,0,4,0,4]
  | .pair => [0,atIndex o .digit,0,atIndex o .digit,0,atIndex o .identity,0,4]
  | .entry => [0,atIndex o .pair,4]

def valid (o : Order) (v : Version) (r : Role) :=
  let f := program o v r
  checks o (r.sig.args ++ f.locals) r.sig.results.reverse f.code [] 0 &&
    decide (calls f.code = callList o r)

theorem validation (o v r) : valid o v r = true := by
  cases o <;> cases v <;> cases r <;> decide +kernel

theorem imports_only {o v r i} (hi : i ∈ calls (program o v r).code) (small : i < 8) :
    i = 0 ∨ i = 4 := by
  have eq : calls (program o v r).code = callList o r :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (validation o v r)).2
  rw [eq] at hi
  cases r <;> simp [callList,atIndex] at hi <;> omega

def resolve (o : Order) (i : Nat) : Option Role :=
  if i < 8 then none else (roles o)[i - 8]?

def exported (o : Order) (s : String) : Option Role := do
  let (_, .func n) ← (exports o).find? (·.1 == s) | none
  resolve o n

theorem linkage (o) :
    exported o "tool__tool_main" = some .entry ∧ exported o "result__init" = some .init ∧
    resolve o (atIndex o .pair) = some .pair ∧ resolve o (atIndex o .digit) = some .digit ∧
    resolve o (atIndex o .identity) = some .identity := by cases o <;> decide +kernel

end ResultWasm
