import ExpressionWasm.Simulation

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Expressions (bound)
open ExpressionTyped (duration fee steps cap instanceAt terminal limit stabilized)

-- This side condition makes the scheduled duration exact even when
-- the last host call refuses. There is no silent suffix after a debit.
def orderedCharges : List Op → Bool
  | [] => true
  | o::os => (o != charge || os.isEmpty) && orderedCharges os

theorem charging (t) :
    (reference t).meter.blocks.all (fun b => orderedCharges b.ops) = true := by
  cases t <;> decide +kernel

def Running (v : VM) := ∀ z w, v ≠ .halt z w
def Until (v : VM) (n : Nat) := ∀ i, i < n → Running (walk i v)

theorem earlier {v : VM} {n : Nat} (live : Running (walk n v)) (i : Nat) (le : i ≤ n) :
    Running (walk i v) := by
  intro z w stop
  apply live z w
  rw [←Nat.add_sub_of_le le,compose,stop,halted]

theorem before_last {v : VM} {n : Nat} (live : Running (walk n v)) : Until v (n+1) :=
  fun i h => earlier live i (Nat.le_of_lt_succ h)

theorem add_time {v w : VM} {n m : Nat} (eq : walk n v = w) (a : Until v n)
    (b : Until w m) : Until v (n+m) := by
  intro i lt
  by_cases hi : i < n
  · exact a i hi
  rw [←Nat.add_sub_of_le (show n ≤ i by omega),compose,eq]
  exact b _ (by omega)

theorem running_image {s : State} {k : Nat} (live : s.phase = .live k) (ts p) :
    Running (image ts p s) := by
  simp [Running,image,live]

theorem preserved {s : State} {k : Nat} (live : s.phase = .live k) {o}
    (other : o ≠ charge) (ok : ¬Failed (exec s o)) :
    (exec s o).phase = .live k := by
  cases o with
  | extra =>
    simp only [exec,live] at ok ⊢
    split <;> simp_all [Failed,assign,invalid]
  | base o =>
    cases o <;> try exact False.elim (other rfl)
    all_goals simp only [exec,BufferCore.exec,live] at ok ⊢
    all_goals repeat' split
    all_goals simp_all [Failed,assign,invalid]

theorem no_early_op {P ts k} (ops : List Op) (types : ops.all (opOK ts) = true)
    (pc : PC) (s : State) (live : s.phase = .live k)
    (ready : ∀ n, Ready P ((ops.take n).foldl exec s)) (pay : orderedCharges ops = true) :
    Until (image ts (codeFor ops pc) s) (ops.flatMap emit).length := by
  induction ops generalizing s with
  | nil => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | cons o ops ih =>
    simp only [orderedCharges,Bool.and_eq_true] at pay
    by_cases debit : o = charge
    · have last : ops = [] := by simpa [debit] using pay.1
      subst o ops
      apply before_last (n := 1)
      simp [Running,walk,image,live,codeFor,prepend,emit,charge,BufferWasm.emit,step,
        action,resume,BufferWasm.action]
    simp only [List.all_cons,Bool.and_eq_true] at types
    have a : Ready P s := ready 0
    have b : Ready P (exec s o) := ready 1
    have next := preserved live debit b.2.2
    rw [List.flatMap_cons,List.length_append,code_cons]
    have eq := segment_sound types.1 (codeFor ops pc) s a.2.1 b.2.2
    unfold segment at eq
    refine add_time eq ?_ (ih types.2 _ next (fun n => ready (n+1)) pay.2)
    intro i hi
    apply earlier (n := (emit o).length) _ i (Nat.le_of_lt hi)
    rw [eq]
    exact running_image next _ _

end ExpressionWasm
