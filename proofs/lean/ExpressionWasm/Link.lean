import ExpressionWasm.Order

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

-- A single choice of ordered cuts witnesses all step prefixes.
-- This ties the full page to the lexical execution as well as to AIR.
structure Prefix (t xs b) (n : Nat) : Prop where
  linked : Link t xs b (run t xs b n).store (sync t xs b n)
  legal : Legal xs b (atPos t xs b (sync t xs b n)).world
  protected_ : Protected xs b (atPos t xs b (sync t xs b n)).world
  typed : let q := sync t xs b n
          (run t xs b n).store = memory (ExpressionTyped.cut t xs b q.1 q.2).world
  replay : let w := (run t xs b n).store
           w.page = fun a => ((ExpressionCompiler.replayHeap xs w.log).cells a).getD 0
  balance : let w := (run t xs b n).store
            w.credit + BufferCore.spent w.log = b
  input : ∀ j, j < xs.size → some ((run t xs b n).store.page (base+j)) = xs[j]?
  unused : ∀ a, (run t xs b n).store.bump ≤ a → (run t xs b n).store.page a = 0
  access : ∀ i k ls r stack w,
    run t xs b n = .live ⟨.op (.basic (.call i)) k,ls⟩ r stack w → SafeImport i stack w
  safe : ∀ w, run t xs b n ≠ .halt .trap w ∧
    ∀ j, run t xs b n ≠ .halt (.forbidden j) w

theorem protected_run (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n) :
    Prefix t xs b n := by
  let q := sync t xs b n
  let s := atPos t xs b q
  have eq : (run t xs b n).store = memory s.world := (link_at hx b n (t := t)).2
  have legal : Legal xs b s.world := all_cuts _ _ _ _ _
  have hp := BufferCore.protected_world hx legal
  refine ⟨link_at hx b n,legal,hp,?_,?_,?_,?_,?_,
    fun _ _ _ _ _ _ h => import_args t hx h,no_trap t hx b n⟩
  · exact eq.trans (congrArg memory ((ExpressionTyped.connected t).cuts xs b q.1 q.2).world.symm)
  · dsimp only
    rw [eq]
    simp only [memory,←ExpressionCompiler.recover_heap legal]
  · dsimp only; rw [eq]; exact hp.balance
  · intro j hj
    rw [eq]
    simp [memory,hp.input j hj,Array.getElem?_eq_getElem hj]
  · intro a big
    rw [eq] at big ⊢
    simp [memory,hp.unused a big]

theorem reverse_typed (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b k i) :
    ∃ n, time t xs b k ≤ n ∧ n ≤ time t xs b (k+1) ∧
      (run t xs b n).store = memory (cut t xs b k i).world ∧
      (run t xs b n).store = memory (ExpressionTyped.cut t xs b k i).world := by
  obtain ⟨n,x,y,z⟩ := reverse_cut t hx b k i
  exact ⟨n,x,y,z,z.trans (congrArg memory ((ExpressionTyped.connected t).cuts xs b k i).world.symm)⟩

theorem zero_sync (t xs b) : sync t xs b 0 = (0,0) := rfl

theorem settled_sync (t) {xs : Array UInt8} (hx : xs.size ≤ bound)
    {b n} (le : finishTime t xs b ≤ n) : sync t xs b n = last t xs b := by
  obtain ⟨z,same,_⟩ := terminates_as t hx b
  exact sync_end ((finite t hx b n le).trans same)

theorem ordered (t xs b i j) (le : i ≤ j) :
    ∃ more, more ++ (run t xs b i).store.log = (run t xs b j).store.log := by
  have h := monotone (j-i) (run t xs b i)
  unfold run at *
  rw [←compose,Nat.add_sub_of_le le] at h
  rcases h with same|lt
  · exact ⟨[],by rw [same,List.nil_append]⟩
  exact lt.2

end ExpressionWasm
