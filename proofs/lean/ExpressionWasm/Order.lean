import ExpressionWasm.Safety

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
open ExpressionTyped (Before block_ops cut_order steps_log)

abbrev Pos := Nat × Nat
def Earlier (a b : Pos) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem within_block {i j : Nat} (le : i ≤ j) (t xs b k) :
    Before (cut t xs b k i) (cut t xs b k j) := by
  unfold cut atOp
  cases (trace t xs b k).phase <;> try exact .refl _
  rename_i pc
  dsimp only
  cases (reference t).meter.blocks[pc]? <;> try exact .refl _
  rename_i z
  let ops := z.ops.take j
  have eq : ops.take i = z.ops.take i := by simp [ops,List.take_take,le]
  have a := List.foldl_append (l := ops.take i) (l' := ops.drop i)
    (f := exec) (b := trace t xs b k)
  rw [List.take_append_drop,eq] at a
  dsimp only
  unfold ops at a
  rw [a]
  exact block_ops ..

theorem forward {k i l j : Nat} (h : Earlier (k,i) (l,j)) (t xs b) :
    Before (cut t xs b k i) (cut t xs b l j) := by
  rcases h with lt|⟨eq,le⟩
  · have first : Before (cut t xs b k i) (trace t xs b (k+1)) := by
      rw [next_state]
      exact (cut_order _ _ _).2
    change k < l at lt
    have middle : Before (trace t xs b (k+1)) (trace t xs b l) := by
      conv => rhs; rw [←Nat.add_sub_of_le (show k+1 ≤ l from lt)]
      unfold trace
      conv => rhs; rw [run_more]
      exact steps_log _ _ _
    exact first.trans (middle.trans (cut_order _ _ _).1)
  · change k = l at eq
    subst l
    exact within_block le ..

def last (t : Guest) (xs : Array UInt8) (b : Nat) : Pos := (duration t xs b,0)
def atPos (t xs b) (q : Pos) := cut t xs b q.1 q.2

def Link (t xs b) (w : Store) (q : Pos) :=
  Earlier q (last t xs b) ∧ w = memory (atPos t xs b q).world

theorem exists_link (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n : Nat) :
    ∃ q, Link t xs b (run t xs b n).store q := by
  obtain ⟨k,i,eq⟩ := prefixes t hx b n
  by_cases lt : k < duration t xs b
  · exact ⟨(k,i),.inl lt,eq⟩
  have same : trace t xs b k = lastState t xs b :=
    (terminal t hx b (Nat.le_of_not_gt lt)).trans (terminal t hx b (Nat.le_refl _)).symm
  refine ⟨last t xs b,.inr ⟨rfl,Nat.le_refl _⟩,?_⟩
  rw [eq,show atPos t xs b (last t xs b) = lastState t xs b from zero_cut t hx b _]
  rw [cut,same]
  have done := ended t hx b
  unfold atOp
  cases ph : (lastState t xs b).phase <;> try rfl
  exact False.elim (done _ ph)

-- Choose once per distinct store. Strict event growth forces the order
-- of any two different stores on this run.
noncomputable def locate (t : Guest) (xs : Array UInt8) (b : Nat) (w : Store) : Pos := by
  classical
  exact if h : ∃ q, Link t xs b w q then Classical.choose h else (0,0)

noncomputable def sync (t : Guest) (xs : Array UInt8) (b n : Nat) : Pos :=
  if n = 0 then (0,0) else
  match run t xs b n with
  | .halt .. => last t xs b
  | v => locate t xs b v.store

theorem link_at {t : Guest} {xs : Array UInt8} (hx : xs.size ≤ bound) (b n) :
    Link t xs b (run t xs b n).store (sync t xs b n) := by
  by_cases zero : n = 0
  · subst n
    rw [sync,if_pos rfl]
    refine ⟨by simp only [Earlier,last]; omega,?_⟩
    simp only [atPos,zero_cut t hx,run,walk,machine,entry (verified t),project,image_store]
    rfl
  have found := exists_link t hx b n
  rw [sync,if_neg zero]
  cases eq : run t xs b n with
  | halt z w =>
    have same := (halt_iff t hx _ _ _ _).mp eq
    refine ⟨.inr ⟨rfl,Nat.le_refl _⟩,?_⟩
    change (VM.halt z w).store = memory (cut t xs b (duration t xs b) 0).world
    rw [←same.2,final,project,image_store,zero_cut t hx];rfl
  | _ =>
    rw [eq] at found
    dsimp only
    unfold locate
    rw [dif_pos found]
    exact Classical.choose_spec found

theorem sync_end {t : Guest} {xs : Array UInt8} {b n : Nat}
    {z w} (h : run t xs b n = .halt z w) : sync t xs b n = last t xs b := by
  have nz : n ≠ 0 := by rintro rfl; contradiction
  rw [sync,if_neg nz,h]

theorem coherent {t : Guest} {xs : Array UInt8} (hx : xs.size ≤ bound) (b i j : Nat)
    (le : i ≤ j) : Earlier (sync t xs b i) (sync t xs b j) := by
  have left := link_at (t := t) hx b i
  have right := link_at (t := t) hx b j
  by_cases late : sync t xs b j = last t xs b
  · rw [late]
    exact left.1
  by_cases first : i = 0
  · rw [first,show sync t xs b 0 = (0,0) from rfl]
    simp only [Earlier]; omega
  have pos : j ≠ 0 := by omega
  have ordinary (n : Nat) (nz : n ≠ 0) (neq : sync t xs b n ≠ last t xs b) :
      sync t xs b n = locate t xs b (run t xs b n).store := by
    rw [sync,if_neg nz]
    cases eq : run t xs b n <;> try rfl
    exact False.elim (neq (sync_end eq))
  have early : sync t xs b i = locate t xs b (run t xs b i).store := by
    rw [sync,if_neg first]
    cases h : run t xs b i <;> try rfl
    rename_i z w
    have y : run t xs b j = .halt z w := by
      unfold run at *
      rw [←Nat.add_sub_of_le le,compose,h,halted]
    exact False.elim (late (sync_end y))
  have prog := monotone (j-i) (run t xs b i)
  unfold run at prog
  rw [←compose,Nat.add_sub_of_le le] at prog
  change BufferWasm.Progress (run t xs b i).store (run t xs b j).store at prog
  rcases prog with e|⟨lt,_⟩
  · rw [early,ordinary j pos late,e]
    exact .inr ⟨rfl,Nat.le_refl _⟩
  by_cases ordered : Earlier (sync t xs b i) (sync t xs b j)
  · exact ordered
  have rev : Earlier (sync t xs b j) (sync t xs b i) := by
    unfold Earlier at *
    omega
  have a : Before (atPos t xs b (sync t xs b j)) (atPos t xs b (sync t xs b i)) :=
    forward rev t xs b
  obtain ⟨l,eq⟩ := a
  rw [left.2,right.2] at lt
  simp only [memory,eq,List.length_append] at lt
  omega

end ExpressionWasm
