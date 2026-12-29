import BufferCore.Contract

namespace BufferCore

/-- The world visible after any number of statements of a block. The
    final terminator and its abstract payment take effect at step. -/
def partialBlock (p : Program) (s : State) (n : Nat) : State :=
  match s.phase with
  | .live k =>
    match p.blocks[k]? with
    | none => s
    | some b => (b.ops.take n).foldl exec s
  | _ => s

def Failed (s : State) := s.phase = .invalid ∨ s.phase = .noSpace

theorem after_failure {s : State} (h : Failed s) (ops : List Op) :
    ops.foldl exec s = s := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have fixed : exec s op = s := by rcases h with h|h <;> simp [exec,h]
    rw [List.foldl_cons,fixed,ih]

theorem no_recovery {p s n} (mode : Bool) (bad : Failed (partialBlock p s n)) :
    Failed (step p mode s) := by
  unfold partialBlock at bad
  unfold step
  split at bad
  · rename_i k pc
    simp only [pc]
    split at bad
    · rename_i none
      rw [none]
      exact .inl rfl
    · rename_i b some
      rw [some]
      have eq : b.ops.foldl exec s = (b.ops.take n).foldl exec s := by
        calc
          _ = (b.ops.take n ++ b.ops.drop n).foldl exec s := by rw [List.take_append_drop]
          _ = _ := by rw [List.foldl_append,after_failure bad]
      simp only [block,eq]
      generalize (b.ops.take n).foldl exec s = t at bad ⊢
      rcases bad with h|h <;> split <;> simp [Failed,finish,exec,h]
  · split
    · grind
    · exact bad

theorem instruction_prefix {p xs ys ptr cost clock} (ok : Correct p xs ys ptr cost clock)
    (hx : xs.size ≤ 4096) (b k n : Nat) (metered : Bool) :
    let q := if metered then p.meter else p
    let t := partialBlock q (run q (!metered) k (start xs b)) n
    Legal xs b t.world ∧ Protected xs b t.world ∧ ¬Failed t := by
  intro q t
  have good : Legal xs b t.world := by
    unfold t partialBlock
    split
    · split
      · exact prefixes ..
      · exact ops_legal _ _ (prefixes ..)
    · exact prefixes ..
  refine ⟨good,protected_world hx good,?_⟩
  intro bad
  have failed : Failed (run q (!metered) (k+1) (start xs b)) := by
    rw [compose]
    exact no_recovery _ bad
  have f := (ok b).1 (k+1)
  have e : run q (!metered) (k+1) (start xs b) = run p true (k+1) (start xs b) := by
    cases metered
    · rfl
    · exact f.1
  rw [e] at failed
  exact failed.elim f.2.2.2.1 f.2.2.2.2

/-- Replay projected effects only. This is used on legal traces, not as
    a decision procedure for program execution or caller permission. -/
def replay (xs : Array UInt8) (b : Nat) : List Event → Option World
  | [] => some (.start xs b)
  | e :: tail => do
    let w ← replay xs b tail
    match e with
    | .read a v =>
      guard (w.heap.read a = some v)
      return w.load a v
    | .write a v =>
      guard (w.heap.writable a)
      return w.store a v
    | .alloc a n =>
      guard (w.heap.top = a)
      return w.grow n (← w.heap.reserve n)
    | .debit =>
      guard (w.fuel ≠ 0)
      return w.pay
    | .refused =>
      guard (w.fuel = 0)
      return w.refuse
    | .returned v => return w.send v

theorem recover {xs b w} (h : Legal xs b w) : replay xs b w.log = some w := by
  induction h with
  | start => rfl
  | read _ ok ih => simp [World.load,replay,ih,ok,guard]
  | write _ ok ih => simp [World.store,replay,ih,ok,guard]
  | reserve _ ok ih => simp [World.grow,replay,ih,ok,guard]
  | paid _ ok ih => simp [World.pay,replay,ih,ok,guard]
  | denied _ ok ih => simp [World.refuse,replay,ih,ok,guard]
  | sent _ ih => simp [World.send,replay,ih]

theorem refused_world {p xs ys ptr cost clock} (ok : Correct p xs ys ptr cost clock)
    {b k : Nat} (low : b < cost) (time : clock ≤ k) :
    let w := (run p true k (start xs b)).world
    let full := (run p true k (start xs cost)).world
    replay xs b (.refused :: strip (cost-b) full.log) = some w := by
  have h := recover ((ok b).1 k).2.1
  have z := (ok b).2 k time
  dsimp only at z ⊢
  rw [if_neg (Nat.not_le.mpr low)] at z
  rw [z.2.2] at h
  exact h

/- Bump allocation is monotone. The same output bound holds at every
    prefix, even when the remaining budget cannot pay the next debit. -/
namespace Allocation

def reserves : List Event → Nat
  | [] => 0
  | (.alloc _ n)::l => n + reserves l
  | _::l => reserves l

theorem accounted {xs b w} (h : Legal xs b w) :
    w.heap.top = base + xs.size + reserves w.log := by
  induction h with
  | start => rfl
  | reserve _ ok ih =>
    have grown := (reserve_exact ok).2.1
    simp only [World.grow, reserves, grown]
    omega
  | read _ _ ih | write _ _ ih | paid _ _ ih | denied _ _ ih | sent _ ih => exact ih

theorem strip_bound (n : Nat) (log : List Event) : reserves (strip n log) ≤ reserves log := by
  induction log generalizing n with
  | nil => cases n <;> simp [strip]
  | cons e l ih =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      have small := ih n
      have more := ih (n+1)
      cases e <;> simp only [strip,reserves] <;> omega

abbrev top (s : State) := s.world.heap.top

theorem exec_mono (op : Op) (s : State) : top s ≤ top (exec s op) := by
  cases op <;> simp only [top,exec]
  all_goals repeat' split
  all_goals first | exact Nat.le_refl _ | skip
  all_goals
    rename_i h
    simp only [World.grow]
    rw [(reserve_exact h).2.1]
    omega

theorem ops_mono (ops : List Op) (s : State) : top s ≤ top (ops.foldl exec s) := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons op ops ih => exact Nat.le_trans (exec_mono op s) (ih _)

theorem finish_mono (e : Exit) (s : State) : top s ≤ top (finish s e) := by
  cases e <;> simp only [finish] <;> repeat' split
  all_goals exact Nat.le_refl _

theorem partial_le_step (p : Program) (s : State) (m : Bool) (n : Nat) :
    top (partialBlock p s n) ≤ top (step p m s) := by
  unfold partialBlock step
  cases s.phase with
  | live k =>
    dsimp only
    cases p.blocks[k]? with
    | none => exact Nat.le_refl _
    | some b =>
      have le : top ((b.ops.take n).foldl exec s) ≤ top (b.ops.foldl exec s) := by
        calc
          _ ≤ top ((b.ops.drop n).foldl exec ((b.ops.take n).foldl exec s)) := ops_mono _ _
          _ = _ := by rw [←List.foldl_append,List.take_append_drop]
      unfold block
      dsimp only
      split
      · exact Nat.le_trans le (Nat.le_trans (exec_mono _ _) (finish_mono _ _))
      · exact Nat.le_trans le (finish_mono _ _)
  | _ => exact Nat.le_refl _

theorem run_mono (p : Program) (s : State) (m : Bool) (k : Nat) :
    top s ≤ top (run p m k s) := by
  induction k generalizing s with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have le : top s ≤ top (step p m s) := by
      have a := partial_le_step p s m 0
      unfold partialBlock at a
      split at a
      · split at a <;> exact a
      · exact a
    exact Nat.le_trans le (ih _)

theorem terminal_bound {p xs ys ptr cost clock} (ok : Correct p xs ys ptr cost clock)
    (b k : Nat) (hk : clock ≤ k) :
    top (run p true k (start xs b)) ≤ ptr + ys.size := by
  have rule := (ok b).2 k hk
  dsimp only at rule
  split at rule
  · exact Nat.le_of_eq rule.1.2.2.2.1
  · have success := (ok cost).2 k hk
    dsimp only at success
    rw [if_pos (Nat.le_refl _)] at success
    have full := success.1.2.2.2.1
    have a := accounted ((ok cost).1 k).2.1
    have d := accounted ((ok b).1 k).2.1
    rw [rule.2.2] at d
    simp only [reserves] at d
    have sub := strip_bound (cost-b) (run p true k (start xs cost)).world.log
    unfold top
    omega

theorem peak {p xs ys ptr cost clock} (ok : Correct p xs ys ptr cost clock)
    (b k i : Nat) (metered : Bool) :
    let q := if metered then p.meter else p
    let u := partialBlock q (run q (!metered) k (start xs b)) i
    u.world.heap.top ≤ ptr + ys.size := by
  intro q u
  have le := Nat.le_trans (partial_le_step q (run q (!metered) k (start xs b)) (!metered) i)
    (run_mono q _ (!metered) clock)
  have e : run q (!metered) (k + (1+clock)) (start xs b) =
      run p true (k + (1+clock)) (start xs b) := by
    unfold q
    cases metered
    · rfl
    · exact meter_agrees ..
  have bound := terminal_bound ok b (k + (1+clock)) (by omega)
  rw [←e,compose,compose] at bound
  exact Nat.le_trans le bound

end Allocation

end BufferCore
