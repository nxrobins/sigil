import DirectCalls.Queries

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def refs (f : Fn) : List Nat := f.blocks.flatMap fun b => b.ops.filterMap fun
  | .call _ i _ => some i
  | _ => none

def goodOp (slots : List Nat) : Op → Bool
  | .call d _ x => decide (d ≥ 1 ∧ slots[d]? = some 0 ∧ slots[x]? = some 0)
  | other => other.ok slots 1

-- Unary, private scalar frames. Every syntactic edge must have been
-- linked earlier, including edges in branches that are never selected.
def shape (f : Fn) (prior : Nat) :=
  decide (f.slots[0]? = some 0 ∧ f.slots.length ≤ 256 ∧
    0 < f.blocks.length ∧ f.blocks.length ≤ 64) &&
  f.slots.all (· ≤ 1) &&
  f.blocks.all (fun b => decide (b.ops.length ≤ 256) && b.ops.all (goodOp f.slots) &&
    b.exit.ok f.slots f.blocks.length && match b.exit with | .loop .. => false | _ => true) &&
  (refs f).all (· < prior)

def actions : List Op → Regs → (Regs → Plan) → Plan
  | [],r,k => k r
  | .call d i x :: ops,r,k =>
    match r x with
    | none => .bad
    | some v => .ask i v fun y => actions ops (put r d y) k
  | op :: ops,r,k =>
    match evaluate r op with
    | none => .bad
    | some u => actions ops u k

def route (f : Fn) : Nat → Nat → Regs → Plan
  | 0,_,_ => .bad
  | n+1,pc,r =>
    match f.blocks[pc]? with
    | none => .bad
    | some b => actions b.ops r fun s =>
      match b.exit with
      | .ret x => match s x with | some v => .ret v | none => .bad
      | .jump j => route f n j s
      | .branch x y z _ =>
        match s x with
        | none => .bad
        | some v => route f n (if v = 0 then z else y) s
      | .loop .. => .bad

-- Use the existing AIR evaluator directly for call-free functions.
def body (f : Fn) (x : Nat) : Plan :=
  if refs f = [] then
    match invoke f x with
    | some y => .ret y
    | none => .bad
  else route f 24 0 (put (fun _ => none) 0 x)

structure Definition where
  code : Fn
  spec : Contract
deriving DecidableEq, Repr

def checkRow (book : Oracle) (d : Definition) (x : Nat) :=
  match d.spec.lookup x with
  | none => false
  | some a => decide (a.value < 2^63 ∧ a.events.length ≤ 4096) &&
      decide (inferRow book (body d.code x) = some a)

def validates (book : Oracle) (prior : Nat) (d : Definition) :=
  shape d.code prior && decide (0 < d.spec.rows.length ∧ d.spec.rows.length ≤ 256) &&
  (List.range d.spec.rows.length).all (checkRow book d)

theorem earlier {book n d} (h : validates book n d = true) {i} (edge : i ∈ refs d.code) :
    i < n := by
  simp only [validates,shape,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1.2 _ edge)

theorem checkedRow {book n d} (h : validates book n d = true) {x a}
    (row : d.spec.lookup x = some a) :
    (a.value < 2^63 ∧ a.events.length ≤ 4096) ∧ Checked book (body d.code x) a := by
  have hx : x < d.spec.rows.length := List.getElem?_eq_some_iff.mp row |>.choose
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 x (List.mem_range.mpr hx)
  simp only [checkRow,row,Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨test.1,derivation test.2⟩

-- No result or trace from the contract is used as an implementation.
def activate (runChild : Runner) (d : Definition) (x : Nat) (s : Ledger) :=
  if x < d.spec.rows.length then performPlan runChild (body d.code x) s else .fault

theorem activation {book n d} (checked : validates book n d = true)
    {runChild} (ih : Realizes book runChild) {x a} (row : d.spec.lookup x = some a) (s) :
    activate runChild d x s = issue a s := by
  have hx : x < d.spec.rows.length := List.getElem?_eq_some_iff.mp row |>.choose
  rw [activate,if_pos hx]
  exact compose ih _ _ (infer_complete (checkedRow checked row).2) _

end DirectCalls
