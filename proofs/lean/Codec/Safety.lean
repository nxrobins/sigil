import Codec.Transfer

namespace Codec.Air

def spent : List Event → Nat
  | [] => 0
  | .debit::tail => spent tail + 1
  | _::tail => spent tail

-- All heap access and call events are checked relative to the actual
-- allocation and subject. Even a stopped run has to preserve this history.
def permitted (t : Tool) (xs : Array Byte) (space : Option Nat) : Event → Prop
  | .debit | .refused | .returned _ => True
  | .call arg y => arg < domain t ∧ y = summary t arg
  | .read p v => p ≥ 1024 ∧ xs[p-1024]? = some v
  | .alloc p n => p = 1024+xs.size ∧ space = some n ∧ p+n ≤ 65536
  | .write p _ => ∃ n, space = some n ∧ 1024+xs.size ≤ p ∧ p < 1024+xs.size+n

def Allowed (t : Tool) (xs : Array Byte) (b : Nat) (w : Store) :=
  w.input = xs ∧ w.credit + spent w.log = b ∧
  (∀ ys, w.output = some ys → 1024+xs.size+ys.size ≤ 65536) ∧
  ∀ e ∈ w.log, permitted t xs (w.output.map Array.size) e

theorem allocation {t xs b w} (h : Allowed t xs b w) (empty : w.output = none)
    (n : Nat) (cap : w.base+n ≤ 65536) :
    Allowed t xs b {w with
      output := some (Array.replicate n none)
      log := .alloc w.base n :: w.log} := by
  obtain ⟨left,credit,_,prior⟩ := h
  rw [empty] at prior
  refine ⟨left,credit,?_,?_⟩
  · intro ys eq
    simp at eq
    subst ys
    simpa [Store.base,left] using cap
  intro e mem
  rcases List.mem_cons.mp mem with rfl|old
  · exact ⟨by rw [Store.base,left],by simp,cap⟩
  specialize prior e old
  cases e <;> simp [permitted] at prior ⊢ <;> assumption

theorem paid_ok {t xs b s} (h : Allowed t xs b s.world) :
    Allowed t xs b (charge s).world := by
  rcases s with ⟨p,r,w⟩
  cases p <;> try exact h
  change Allowed t xs b w at h
  unfold charge
  simp only
  split
  · exact ⟨h.1,h.2.1,h.2.2.1,by
      intro e he
      rcases List.mem_cons.mp he with rfl|old
      · trivial
      exact h.2.2.2 e old⟩
  · refine ⟨h.1,?_,h.2.2.1,?_⟩
    · have := h.2.1; simp only [spent]; omega
    intro e he
    rcases List.mem_cons.mp he with rfl|old
    · trivial
    exact h.2.2.2 e old

theorem written {t xs b w ys p} (h : Allowed t xs b w)
    (buf : w.output = some ys) (start : w.base ≤ p) (cap : p-w.base < ys.size) (v : Byte) :
    Allowed t xs b {w with
      output := some (ys.setIfInBounds (p-w.base) (some v))
      log := .write p v :: w.log} := by
  have size := h.2.2.1 ys buf
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro zs eq
    simp at eq
    subst zs
    simpa using size
  intro e he
  rcases List.mem_cons.mp he with rfl|old
  · simp only [Store.base,h.1] at start cap
    exact ⟨ys.size,by simp,start,by omega⟩
  have prior := h.2.2.2 e old
  rw [buf] at prior
  simpa using prior

theorem act_ok {t xs b s} (h : Allowed t xs b s.world) (op : Op) :
    Allowed t xs b (act (spec t) s op).world := by
  unfold act
  split
  · dsimp only
    split
    · exact paid_ok h
    · split <;> try exact h
      split <;> try exact h
      rename_i v _ _ _ y ok
      have good : v < domain t ∧ y = summary t v := by
        simp [spec,checkedCall] at ok
        exact ⟨ok.1,ok.2.symm⟩
      refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|old
      · exact good
      exact h.2.2.2 e old
    · split <;> try exact h
      split <;> try exact h
      exact allocation h ‹_› _ ‹_›
    · split <;> try exact h
      split <;> try exact h
      split <;> try exact h
      refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|old
      · exact ⟨‹_›,by rw [←h.1]; assumption⟩
      exact h.2.2.2 e old
    · split <;> try exact h
      split <;> try exact h
      rename_i cap
      exact written h ‹_› cap.1 cap.2.1 _
    · split <;> exact h
  · exact h

theorem finish_ok {t xs b s} (h : Allowed t xs b s.world) (e : Exit) :
    Allowed t xs b (finish s e).world := by
  unfold finish
  repeat' first | exact h | split
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|old
  · trivial
  exact h.2.2.2 e old

theorem ops_ok {t xs b} (ops : List Op) (s : State) (h : Allowed t xs b s.world) :
    Allowed t xs b (ops.foldl (perform (spec t) false) s).world := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
    rw [List.foldl_cons]
    exact ih _ (act_ok h op)

theorem step_ok {t xs b s} (p : Fn) (h : Allowed t xs b s.world) :
    Allowed t xs b (step (spec t) false p s).world := by
  unfold step
  split <;> try exact h
  split <;> try exact h
  exact finish_ok (ops_ok _ _ h) _

theorem run_ok {t xs b} (p : Fn) (k : Nat) (s : State) (h : Allowed t xs b s.world) :
    Allowed t xs b (run (spec t) false p k s).world := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ (step_ok p h)

def cut (call : Target) (p : Fn) (s : State) (n : Nat) :=
  match s.phase with
  | .live pc =>
    match p.blocks[pc]? with
    | some blk => (blk.ops.take n).foldl (perform call false) s
    | none => s
  | _ => s

theorem every_prefix (t : Tool) (xs : Array Byte) (b k n : Nat) :
    let p := (entry t).meter
    let s := run (real t) false p k (begin xs b)
    Allowed t xs b (cut (real t) p s n).world := by
  rw [agree]
  have init : Allowed t xs b (begin xs b).world := by
    simp [Allowed,begin,spent]
  have h := run_ok (entry t).meter k _ init
  dsimp only
  unfold cut
  split <;> try exact h
  split <;> try exact h
  exact ops_ok _ _ h

theorem refused_first (p : Fn) (call : Target) (s : State) (n : Nat)
    (stop : s.phase = .exhausted) : run call false p n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,show step call false p s = s by simp [step,stop],ih]

theorem no_charge (call : Target) (s : State) (pc : Nat)
    (live : s.phase = .live pc) (zero : s.world.credit = 0) (dst f arg : Nat) :
    let u := perform call true s (.call dst f arg)
    u.phase = .exhausted ∧ u.regs = s.regs ∧ u.world.input = s.world.input ∧
      u.world.output = s.world.output ∧ u.world.credit = 0 ∧
      u.world.log = .refused :: s.world.log := by
  simp [perform,act,charge,live,zero]

end Codec.Air
