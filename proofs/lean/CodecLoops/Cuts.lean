import CodecLoops.Outcome

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- The history is stored newest first. All effects before a refusal are
-- a chronological prefix of the full execution, including the allocation.
theorem ordered (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 4096) {b : Nat}
    {s : State} (align : Align s (final t xs b)) :
    ∃ d e, history t xs = d ++ e ∧
      (s.world.log = e ∨ (e ≠ [] ∧ s.world.log = .refused :: e)) := by
  obtain ⟨d,extension⟩ := align.trace
  rcases show cost t xs.size ≤ b ∨ b < cost t xs.size by omega with paid|low
  · have h : (final t xs b).world.log = history t xs :=
      congrArg Store.log (funded t hx paid).2.2.2
    exact ⟨d,_,h.symm.trans extension,.inl rfl⟩
  have h := (exhausted t hx low).trace.symm.trans extension
  obtain ⟨nz,f,hist⟩ := shorter t xs b
  cases d with
  | nil => exact ⟨f,_,hist,.inr ⟨nz,h.symm⟩⟩
  | cons e rest =>
    have eq := (List.cons.inj h).2
    exact ⟨f++rest,_,by rw [hist,eq,List.append_assoc]; rfl,.inl rfl⟩

def Contiguous (xs : Array Byte) (w : Store) :=
  (w.log = [] ∧ w.output = none) ∨
  ∃ front : Bytes, (∃ tail, format xs.toList = front ++ tail) ∧
    w.log.filterMap alloc = [(delta xs,capacity xs)] ∧
    w.log.filterMap output = (cells (delta xs) front).reverse ∧
    w.output = some (filled front (capacity xs))

theorem contiguous (t : Kind) {xs : Array Byte} {w : Store} {d e : History}
    (pre : history t xs = d ++ e)
    (logs : w.log = e ∨ (e ≠ [] ∧ w.log = .refused :: e))
    (mem : w.output = image (1024+xs.size) w.log) :
    Contiguous xs w := by
  by_cases nil : e = []
  · have p : w.log = [] := (logs.resolve_right (fun h => h.1 nil)).trans nil
    rw [p] at mem
    exact .inl ⟨p,mem⟩
  obtain ⟨front,tail,a,o,h⟩ := written_prefix t xs nil ⟨d,pre⟩
  refine .inr ⟨front,tail,?_⟩
  rw [mem]
  rcases logs with eq|⟨_,eq⟩ <;> rw [eq] <;> exact ⟨a,o,h⟩

theorem read_order (t : Kind) {xs : Array Byte} {w : Store} {d e : History}
    (pre : history t xs = d ++ e)
    (logs : w.log = e ∨ (e ≠ [] ∧ w.log = .refused :: e)) :
    (w.log.filterMap input).reverse =
      cells 1024 (xs.toList.take (w.log.filterMap input).length) := by
  have eq := (complete_order t xs).1
  rw [pre,List.filterMap_append] at eq
  have rev := congrArg List.reverse eq
  rw [List.reverse_append,List.reverse_reverse] at rev
  have read : w.log.filterMap input = e.filterMap input := by
    rcases logs with h|⟨_,h⟩ <;> rw [h] <;> rfl
  rw [read,←takeCells,←rev]
  symm
  simpa only [List.length_reverse] using List.take_left
    (l₁ := (e.filterMap input).reverse) (l₂ := (d.filterMap input).reverse)

structure Prefix (t : Kind) (xs : Array Byte) (b : Nat) (u : State) : Prop where
  permissions : Allowed t.tool xs b u.world
  progress : u.phase ≠ .fault ∧ u.phase ≠ .noSpace
  result : ∀ ys, readResult u = some ys → cost t xs.size ≤ b ∧ ys = format xs.toList
  trace : ∃ d, (final t xs b).world.log = d ++ u.world.log
  reads : (u.world.log.filterMap input).reverse =
    cells 1024 (xs.toList.take (u.world.log.filterMap input).length)
  bytes : Contiguous xs u.world

theorem every_cut (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 4096) (b k i : Nat) :
    Prefix t xs b (cut (real t.tool) (entry t.tool).meter (reached t.tool xs b k) i) := by
  have stop := halted t hx b
  have closedEnd : Closed (final t xs b) := by
    intro j
    rcases stop with ⟨v,p⟩|p <;> rw [p] <;> simp
  have align := cut_aligned t.tool xs b k i _ closedEnd
  obtain ⟨d,e,pre,logs⟩ := ordered t hx align
  obtain ⟨f,n,res,trace⟩ := never_failed (n := clock t xs.size) stop k i
  refine ⟨every_prefix ..,⟨f,n⟩,?_,trace,read_order t pre logs,
    contiguous t pre logs (memory_prefix ..)⟩
  intro ys exposed
  have ok := (result_iff t hx b _ ys).mp (res ys exposed)
  exact ⟨ok.1,ok.2.2⟩

-- Only a return terminator can make bytes externally visible. An
-- instruction cut within a basic block still has the entry observation.
theorem expose_op (call : Target) (op : Op) (s : State) :
    readResult (perform call false s op) = readResult s := by
  change readResult (act call s op) = _
  unfold act
  split
  · rename_i pc live
    rw [show readResult s = none by simp [readResult,live]]
    repeat' first | rfl | dsimp only [charge] | split
    all_goals simp [readResult,live]
  rfl

theorem expose_fold (call : Target) (ops : List Op) (s : State) :
    readResult (ops.foldl (perform call false) s) = readResult s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons,ih,expose_op]

theorem visible (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 4096)
    (b k i : Nat) (ys : Bytes) :
    readResult (cut (real t.tool) (entry t.tool).meter (reached t.tool xs b k) i) = some ys ↔
      cost t xs.size ≤ b ∧ clock t xs.size ≤ k ∧ ys = format xs.toList := by
  rw [← result_iff t hx b k ys]
  unfold cut
  split <;> try rfl
  split <;> try rfl
  rw [expose_fold]

end Codec.Loops
