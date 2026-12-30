import CodecWasm.Simulation

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)
open Codec.Loops (Align then_align unchanged fold_align)
open Codec.Typed (schedule)

abbrev Pos := Nat × Nat
def Earlier (a b : Pos) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem within_block {i j : Nat} (le : i ≤ j) (t xs b k) :
    Align (point t xs b k i) (point t xs b k j) := by
  unfold point before cut
  cases (runAt t xs b k).phase <;> try exact unchanged _
  rename_i pc
  simp only
  cases (entry t).meter.blocks[pc]? <;> try exact unchanged _
  rename_i z
  let ops := z.ops.take j
  have eq : ops.take i = z.ops.take i := by simp [ops,List.take_take,le]
  have a := List.foldl_append (l := ops.take i) (l' := ops.drop i)
    (f := perform (real t) false) (b := runAt t xs b k)
  rw [List.take_append_drop,eq] at a
  dsimp only
  unfold ops at a
  rw [a]
  exact fold_align ..

theorem forward {k i l j : Nat} (h : Earlier (k,i) (l,j)) (t xs b) :
    Align (point t xs b k i) (point t xs b l j) := by
  rcases h with lt|⟨eq,le⟩
  · have first : Align (point t xs b k i) (runAt t xs b (k+1)) := by
      rw [future]
      exact Codec.Loops.blockCut ..
    have last := within_block (Nat.zero_le j) t xs b l
    rw [origin] at last
    exact then_align first (then_align (Codec.Loops.later lt) last)
  · change k = l at eq
    subst l
    exact within_block le ..

def last (t : Tool) (xs : Array Byte) : Pos := ((schedule t xs).ticks,0)

def atPos (t xs b) (q : Pos) := point t xs b q.1 q.2

def Link (t xs b) (w : Store) (q : Pos) :=
  Earlier q (last t xs) ∧ w = memory (atPos t xs b q).world

theorem exists_link {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b n : Nat) :
    ∃ q, Link t xs b (trace t xs b n).store q := by
  obtain ⟨k,i,eq⟩ := prefixes hx b n
  by_cases lt : k < (schedule t xs).ticks
  · exact ⟨(k,i),.inl lt,eq⟩
  have closed : Codec.Loops.Closed (stopAt t xs b) := by
    intro pc; rcases terminal hx b with a|a <;> rw [a] <;> simp
  have align := forward (k := (schedule t xs).ticks) (i := 0) (l := k) (j := i)
    (by simp only [Earlier]; omega) t xs b
  rw [origin] at align
  refine ⟨last t xs,.inr ⟨rfl,Nat.le_refl _⟩,?_⟩
  simp only [last,atPos,origin,eq,align.stopped closed]

-- Choose once per distinct store. Strict event growth forces the order
-- of any two different stores on this run.
noncomputable def locate (t : Tool) (xs : Array Byte) (b : Nat) (w : Store) : Pos := by
  classical
  exact if h : ∃ q, Link t xs b w q then Classical.choose h else (0,0)

noncomputable def sync (t : Tool) (xs : Array Byte) (b n : Nat) : Pos :=
  if n = 0 then (0,0) else
  match trace t xs b n with
  | .halt .. => last t xs
  | v => locate t xs b v.store

theorem link_at {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b n) :
    Link t xs b (trace t xs b n).store (sync t xs b n) := by
  by_cases zero : n = 0
  · subst n
    rw [sync,if_pos rfl]
    refine ⟨by simp only [Earlier,last]; omega,?_⟩
    simp only [atPos,origin,trace,walk,machine,start (checked t),project,image_store]
    rfl
  have found := exists_link hx b n
  rw [sync,if_neg zero]
  cases eq : trace t xs b n with
  | halt z w =>
    obtain ⟨_,same⟩ := unique hx eq
    exact ⟨.inr ⟨rfl,Nat.le_refl _⟩,by rw [same,atPos,last,origin]; rfl⟩
  | _ =>
    rw [eq] at found
    dsimp only
    unfold locate
    rw [dif_pos found]
    exact Classical.choose_spec found

theorem sync_end {t : Tool} {xs : Array Byte} {b n : Nat}
    {z w} (h : trace t xs b n = .halt z w) : sync t xs b n = last t xs := by
  have nz : n ≠ 0 := by rintro rfl; contradiction
  rw [sync,if_neg nz,h]

theorem coherent {t : Tool} {xs : Array Byte} (hx : xs.size ≤ t.limit) (b i j : Nat)
    (le : i ≤ j) : Earlier (sync t xs b i) (sync t xs b j) := by
  have left := link_at hx b i
  have right := link_at hx b j
  by_cases late : sync t xs b j = last t xs
  · rw [late]
    exact left.1
  by_cases first : i = 0
  · rw [first,show sync t xs b 0 = (0,0) from rfl]
    simp only [Earlier]; omega
  have pos : j ≠ 0 := by omega
  have ordinary (n : Nat) (nz : n ≠ 0) (neq : sync t xs b n ≠ last t xs) :
      sync t xs b n = locate t xs b (trace t xs b n).store := by
    rw [sync,if_neg nz]
    cases eq : trace t xs b n <;> try rfl
    exact False.elim (neq (sync_end eq))
  have early : sync t xs b i = locate t xs b (trace t xs b i).store := by
    rw [sync,if_neg first]
    cases h : trace t xs b i <;> try rfl
    rename_i z w
    have y : trace t xs b j = .halt z w := by
      unfold trace at *
      rw [←Nat.add_sub_of_le le,compose,h,halted]
    exact False.elim (late (sync_end y))
  have prog := monotone (callee t) (j-i) (trace t xs b i)
  unfold trace at prog
  rw [←compose,Nat.add_sub_of_le le] at prog
  change Progress (trace t xs b i).store (trace t xs b j).store at prog
  rcases prog with e|⟨lt,_⟩
  · rw [early,ordinary j pos late,e]
    exact .inr ⟨rfl,Nat.le_refl _⟩
  by_cases ordered : Earlier (sync t xs b i) (sync t xs b j)
  · exact ordered
  have rev : Earlier (sync t xs b j) (sync t xs b i) := by
    unfold Earlier at *
    omega
  have a : Align (atPos t xs b (sync t xs b j)) (atPos t xs b (sync t xs b i)) :=
    forward rev t xs b
  obtain ⟨l,eq⟩ := a.trace
  rw [left.2,right.2] at lt
  simp only [memory,eq,List.length_append] at lt
  omega
end CodecWasm
