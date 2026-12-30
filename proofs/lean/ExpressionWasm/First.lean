import ExpressionWasm.Timing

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

theorem no_early_exit {p l h e} (link : exitCheck p l h e = true)
    (types : e.ok p.slots p.blocks.length = true) (s : State) (ok : ¬Failed (finish s e)) :
    Until (image p.slots h.tail s) (exitCost h e s) := by
  have eq := exit_sound link types s ok
  rcases s with ⟨ph,r,w⟩
  cases ph <;> try exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  rename_i k
  cases e with
  | ret x =>
    simp only [Exit.ok,decide_eq_true_eq] at types
    simp only [exitCheck,decide_eq_true_eq] at link
    cases get : r x with
    | none => simp [finish,get,Failed,invalid] at ok
    | some u =>
      have read := local_read types get
      apply before_last (n := 1)
      simp [walk,image,step,link,action,BufferWasm.action,read,resume,Running]
  | _ =>
    intro i hi
    apply earlier _ i (Nat.le_of_lt hi)
    rw [eq]
    unfold project
    simp only [finish] at ok ⊢
    all_goals repeat' split
    all_goals simp_all [Failed,invalid,Running,image]

theorem no_early_block {p l b P} (ok : verify p l b = true) (charged : p.blocks.all (fun b => orderedCharges b.ops) = true) (s : State)
    (ready : ∀ n, Ready P (atOp p s n))
    (endOk : Ready P (tick p false s)) :
    Until (project p l s) (ticks p l s) := by
  rcases s with ⟨ph,r,w⟩
  cases ph with
  | live i =>
    have valid := endOk.2.2
    cases get : p.blocks[i]? with
    | none => simp [tick,get,Failed,invalid] at valid
    | some blk =>
      have mem : i < p.blocks.length := List.getElem?_eq_some_iff.mp get |>.choose
      have linked := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2) i
        (List.mem_range.mpr mem)
      cases hint : l[i]? <;> simp only [checkBlock,get,hint] at linked
      · contradiction
      rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at linked
      obtain ⟨⟨⟨types,term⟩,exitLink⟩,_⟩ := linked
      simp only [atOp,get] at ready
      simp only [tick,get,unitStep] at endOk ⊢
      have here : dest p l i = codeFor blk.ops h.tail := by simp [dest,atBlock,get,hint]
      simp only [ticks,get,hint]
      have proper := List.all_eq_true.mp charged blk (List.mem_of_getElem? get)
      have startEq : project p l ⟨.live i,r,w⟩ =
          image p.slots (codeFor blk.ops h.tail) ⟨.live i,r,w⟩ :=
        congrArg (fun pc => image p.slots pc ⟨.live i,r,w⟩) here
      rw [startEq]
      exact add_time (segments _ types h.tail _ ready).1
        (no_early_op _ types _ _ rfl ready proper) (no_early_exit exitLink term _ endOk.2.2)
  | _ => exact fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem no_early (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b k) :
    Until (machine t xs b) (time t xs b k) := by
  induction k with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    have endOk := prepared t hx b (k+1) 0
    rw [zero_cut t hx,next_state] at endOk
    rw [time]
    exact add_time (execution t hx b k).2.1 ih
      (no_early_block (verified t) (charging t) _ (prepared t hx b k) endOk)

theorem halt_iff (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n z w) :
    run t xs b n = .halt z w ↔ finishTime t xs b ≤ n ∧ final t xs b = .halt z w := by
  rcases Nat.lt_or_ge n (finishTime t xs b) with early|late
  · exact iff_of_false (no_early t hx b _ n early z w)
      (fun h => Nat.not_le_of_gt early h.1)
  rw [finite t hx b n late]
  simp [late]

end ExpressionWasm
