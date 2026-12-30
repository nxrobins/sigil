import Expressions.Programs
import Expressions.Transfer

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

-- Number of blocks to the next loop test or return, including that
-- test or return. Each edge without an intervening debit must descend.
def ranks : Guest → List Nat
  | .interpreter =>
    [2,1,5,3,4,4,1,3,2,1,2,2,1,3,2,1,2,5,3,4,2,1,3,2,1,2,9,3,8,3,7,3,6,3,5,3,4,3,
     1,1,2,2,2,1,1,2,4,3,3,2,1,2,3,2,2,1]
  | .compiler =>
    [2,1,11,2,4,10,1,3,2,1,2,2,1,2,2,1,9,8,4,7,3,3,2,1,6,5,3,4,2,1,3,1,1]

def width : Guest → Nat
  | .interpreter => 9
  | .compiler => 11

def rank (g : Guest) (i : Nat) := (ranks g)[i]?.getD 1

def Next (g : Guest) (i : Nat) : Exit → Prop
  | .ret _ | .loop .. => True
  | .jump k => rank g k < rank g i
  | .branch _ k l _ => rank g k < rank g i ∧ rank g l < rank g i

instance (g i e) : Decidable (Next g i e) := by
  cases e <;> simp only [Next] <;> infer_instance

def validRanks (g : Guest) :=
  let p := reference g
  decide ((ranks g).length = p.blocks.length) &&
    (ranks g).all (fun n => decide (0 < n ∧ n ≤ width g)) &&
    (List.range p.blocks.length).all fun i => p.blocks[i]?.any fun b => decide (Next g i b.exit)

theorem validated (g : Guest) : validRanks g = true := by cases g <;> decide +kernel

theorem rank_range (g : Guest) (i : Nat) : 0 < rank g i ∧ rank g i ≤ width g := by
  unfold rank
  cases h : (ranks g)[i]? with
  | none => cases g <;> decide
  | some n =>
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (validated g)).1).2
    exact of_decide_eq_true (List.all_eq_true.mp ok n (List.mem_of_getElem? h))

theorem edge {g i b} (read : (reference g).blocks[i]? = some b) :
    Next g i b.exit := by
  have ok := (Bool.and_eq_true_iff.mp (validated g)).2
  have row := List.all_eq_true.mp ok i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp read).choose)
  simpa [read] using row

theorem progress_one (s : State) (op : Op) :
    (exec s op).world.fuel ≤ s.world.fuel := by
  cases op with
  | extra => rw [extra_same];exact Nat.le_refl _
  | base op =>
    cases op <;> simp only [exec,BufferCore.exec]
    all_goals repeat' split
    all_goals first | exact Nat.le_refl _ | exact Nat.sub_le _ _

theorem progress_ops (s : State) (ops : List Op) :
    (ops.foldl exec s).world.fuel ≤ s.world.fuel := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons op ops ih => exact Nat.le_trans (ih (exec s op)) (progress_one ..)

def weight (g : Guest) (s : State) :=
  match s.phase with
  | .live i => width g * s.world.fuel + rank g i
  | _ => 0

theorem jumped {g i r e} {w : World} (ok : Next g i e) (a : State)
    (le : a.world.fuel ≤ w.fuel) :
    weight g (unitStep a true ⟨[],e⟩) < weight g ⟨.live i,r,w⟩ := by
  have pos := (rank_range g i).1
  have paid := Nat.mul_le_mul_left (width g) le
  have low (k) (free : a.world.fuel ≠ 0) : width g * (a.world.fuel-1) + rank g k < width g * w.fuel + rank g i := by
    have := (rank_range g k).2
    have less := Nat.mul_le_mul_left (width g)
      (show (a.world.fuel - 1) + 1 ≤ w.fuel by omega)
    rw [Nat.mul_add,Nat.mul_one] at less
    omega
  cases a with | mk ph regs v =>
    cases ph <;> cases e <;> simp only [Next] at ok <;>
      simp only [unitStep,List.foldl_nil,finish,charge,exec,BufferCore.exec,invalid]
    all_goals repeat' split
    all_goals simp only [weight,World.pay,World.refuse] at *
    all_goals first | exact low _ (by assumption) | omega | simp_all only [↓reduceIte,reduceCtorEq]

def Ended (s : State) := ∀ i, s.phase ≠ .live i

theorem descends (g : Guest) (i r w) :
    weight g (tick (reference g) true ⟨.live i,r,w⟩) < weight g ⟨.live i,r,w⟩ := by
  unfold tick
  simp only
  cases h : (reference g).blocks[i]? with
  | none =>
    have pos := (rank_range g i).1
    simp only [weight,invalid]
    omega
  | some a =>
    have IH := jumped (r := r) (w := w) (edge h) _ (progress_ops ⟨.live i,r,w⟩ a.ops)
    exact IH

theorem terminates (g : Guest) (s n) (h : weight g s ≤ n) :
    Ended (runAt (reference g) true n s) := by
  induction n generalizing s with
  | zero =>
    rw [runAt]
    intro i eq
    have pos := (rank_range g i).1
    simp [weight,eq] at h
    omega
  | succ n ih =>
    rw [runAt]
    apply ih
    rcases s with ⟨ph,r,w⟩
    cases ph <;> try exact Nat.zero_le _
    rename_i i
    exact Nat.le_of_succ_le_succ (Nat.le_trans (descends g i r w) h)

def clock (g : Guest) (b : Nat) := width g * b + 2

theorem bounded (g : Guest) (xs : Array UInt8) (b n) (h : clock g b ≤ n) :
    Ended (runAt (reference g).meter false n (start xs b)) := by
  rw [meter_run]
  apply terminates
  cases g <;> exact h

theorem stable {g : Guest} {s} (h : Ended s) (k) :
    runAt (reference g).meter false k s = s := by
  have t : tick (reference g).meter false s = s := by
    unfold tick
    cases he : s.phase <;> try rfl
    exact (h _ he).elim
  induction k with
  | zero => rfl
  | succ k ih => rw [runAt,t,ih]

end Air

end Expressions
