import BufferCore.Machine

namespace BufferCore

theorem reserve_exact {h h' : Heap} {n : Nat} (ok : h.reserve n = some h') :
    h'.floor = h.floor ∧ h'.top = h.top+n ∧ h'.top ≤ 65536 ∧
    h'.cells = h.cells ∧ n < 2^31 := by
  unfold Heap.reserve at ok
  split at ok
  · rename_i size
    cases ok
    exact ⟨rfl,rfl,size.2,rfl,size.1⟩
  contradiction

theorem reserve_failure (k x y : Nat) (r : Regs) (w : World) {v : Word}
    (size : r y = some v) (big : 2^31 ≤ v.toNat ∨ 65536 < w.heap.top+v.toNat) :
    exec ⟨.live k,r,w⟩ (.alloc x y) = ⟨.noSpace,r,w⟩ := by
  have h : ¬(v.toNat < 2^31 ∧ w.heap.top+v.toNat ≤ 65536) := by omega
  simp [exec,size,Heap.reserve,h]

theorem disjoint {h h' : Heap} {n a : Nat} (ok : h.reserve n = some h')
    (old : a < h.top) : ¬(h.top ≤ a ∧ a < h'.top) ∧ h'.cells a = h.cells a := by
  rw [(reserve_exact ok).2.2.2.1]
  exact ⟨by omega,rfl⟩

theorem write_frame {h : Heap} {a i : Nat} {v : UInt8} (diff : i ≠ a) :
    (h.write a v).cells i = h.cells i := if_neg diff

/-- Derivation of actual observations, newest first. The heap is carried
    between edges, so an initialized read has to see the latest write. -/
inductive Legal (xs : Array UInt8) (b : Nat) : World → Prop where
  | start : Legal xs b (.start xs b)
  | read {w a v} : Legal xs b w → w.heap.read a = some v → Legal xs b (w.load a v)
  | write {w a v} : Legal xs b w → w.heap.writable a → Legal xs b (w.store a v)
  | reserve {w n h} : Legal xs b w → w.heap.reserve n = some h → Legal xs b (w.grow n h)
  | paid {w} : Legal xs b w → w.fuel ≠ 0 → Legal xs b w.pay
  | denied {w} : Legal xs b w → w.fuel = 0 → Legal xs b w.refuse
  | sent {w v} : Legal xs b w → Legal xs b (w.send v)

theorem exec_legal {xs b s} (h : Legal xs b s.world) (op : Op) :
    Legal xs b (exec s op).world := by
  cases op <;> simp only [exec]
  all_goals repeat' split
  all_goals
    first
    | exact h
    | exact .paid h (by assumption)
    | exact .denied h (by assumption)
    | exact .read h (by assumption)
    | exact .write h (by assumption)
    | exact .reserve h (by assumption)

theorem finish_legal {xs b s} (h : Legal xs b s.world) (e : Exit) :
    Legal xs b (finish s e).world := by
  cases e <;> simp only [finish]
  all_goals repeat' split
  all_goals first | exact h | exact .sent h

theorem ops_legal {xs b} (ops : List Op) (s : State) (h : Legal xs b s.world) :
    Legal xs b (ops.foldl exec s).world := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih _ (exec_legal h op)

theorem step_legal {xs b s} (h : Legal xs b s.world) (p : Program) (m : Bool) :
    Legal xs b (step p m s).world := by
  unfold step
  split <;> try exact h
  split <;> try exact h
  unfold block
  dsimp only
  split
  · exact finish_legal (exec_legal (ops_legal _ _ h) _) _
  · exact finish_legal (ops_legal _ _ h) _

theorem prefixes (p : Program) (m : Bool) (xs : Array UInt8) (b n : Nat) :
    Legal xs b (run p m n (start xs b)).world := by
  induction n with
  | zero => exact .start
  | succ n ih => rw [compose]; exact step_legal ih p m

def spent : List Event → Nat
  | [] => 0
  | .debit :: tail => spent tail + 1
  | _ :: tail => spent tail

structure Protected (xs : Array UInt8) (b : Nat) (w : World) : Prop where
  balance : w.fuel + spent w.log = b
  floor : w.heap.floor = base + xs.size
  live : w.heap.floor ≤ w.heap.top
  limit : w.heap.top ≤ 65536
  input : ∀ i, i < xs.size → w.heap.cells (base+i) = xs[i]?
  unused : ∀ a, w.heap.top ≤ a → w.heap.cells a = none

theorem protected_world {xs b w} (hx : xs.size ≤ 4096) (ok : Legal xs b w) :
    Protected xs b w := by
  induction ok with
  | start =>
    constructor
    · rfl
    · rfl
    · exact Nat.le_refl _
    · simp [World.start,Heap.start,base]; omega
    · intro i hi
      simp [World.start,Heap.start,Nat.not_lt.mpr (Nat.le_add_right base i)]
    · intro a ha
      change base+xs.size ≤ a at ha
      have h : xs.size ≤ a-base := by omega
      simp [World.start,Heap.start,Array.getElem?_eq_none h]
  | @reserve w n heap _ h ih =>
    obtain ⟨floor,top,limit,cells,_⟩ := reserve_exact h
    have le := ih.live
    refine ⟨ih.balance,floor.trans ih.floor,?_,limit,?_,?_⟩
    · change heap.floor ≤ heap.top
      omega
    · intro i hi
      change heap.cells _ = _
      rw [cells,ih.input i hi]
    · intro a ha
      change heap.top ≤ a at ha
      change heap.cells a = none
      rw [cells,ih.unused a (by omega)]
  | @write w a v _ h ih =>
    unfold Heap.writable at h
    have hf := ih.floor
    refine ⟨ih.balance,ih.floor,ih.live,ih.limit,?_,?_⟩
    · intro i hi
      exact (write_frame (by omega)).trans (ih.input i hi)
    · intro j hj
      change w.heap.top ≤ j at hj
      exact (write_frame (by omega)).trans (ih.unused j hj)
  | paid _ pos ih =>
    refine ⟨?_,ih.floor,ih.live,ih.limit,ih.input,ih.unused⟩
    have := ih.balance
    simp only [World.pay,spent]
    omega
  | read _ _ ih | denied _ _ ih | sent _ ih =>
    exact ⟨ih.balance,ih.floor,ih.live,ih.limit,ih.input,ih.unused⟩


theorem read_exact {h : Heap} {a : Nat} {v : UInt8} (ok : h.read a = some v) :
    base ≤ a ∧ a < h.top ∧ h.cells a = some v := by
  unfold Heap.read at ok
  split at ok
  · rename_i bounds
    exact ⟨bounds.1,bounds.2,ok⟩
  contradiction

theorem store_refused (k x y : Nat) (r : Regs) (w : World) {addr data : Word}
    (ptr : r x = some addr) (value : r y = some data)
    (outside : addr.toNat < w.heap.floor ∨ w.heap.top ≤ addr.toNat) :
    exec ⟨.live k,r,w⟩ (.store x y) = ⟨.invalid,r,w⟩ := by
  have no : ¬w.heap.writable addr.toNat := by unfold Heap.writable; omega
  simp [exec,ptr,value,no,invalid]

end BufferCore
