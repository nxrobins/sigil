import BufferTyped.Prefixes
import BufferTyped.Layouts
import BufferTyped.Tracking

namespace BufferTyped
open BufferCore

theorem deterministic_cursor {l u v s} (a : Aligned l u s) (b : Aligned l v s) :
    u.status = v.status := by
  cases a <;> cases b <;> first | rfl | simp_all

/-- Inactive names can be overwritten arbitrarily at a verified point.
    Only the values of that point's live bindings enter the proof. -/
theorem inactive {p q l} {j : Nat} {t : Point} (ok : validates p q l = true)
    (entry : l[j]? = some t) (v v' : Env) (r : Regs) (w : World)
    (live : Represents v r t.bindings) (agree : ∀ z ∈ t.bindings, v' z.1 = v z.1)
    (k n : Nat) :
    let a := walk k ⟨.live t.cursor,v,w⟩
    let b := walk k ⟨.live t.cursor,v',w⟩
    a.status = b.status ∧ view (partialTick a n) = view (partialTick b n) := by
  have other : Represents v' r t.bindings := by
    intro z hz
    rw [agree z hz]
    exact live z hz
  have left := sync ok (.live w entry live) k
  have right := sync ok (.live w entry other) k
  have same := deterministic_cursor left right
  have after := before_control ok left n false
  rw [same] at after
  exact ⟨same,after.trans (before_control ok right n false).symm⟩

def stage (t : Tool) (m : Bool) := if m then t.program.meter else t.program

def runStage (t : Tool) (m : Bool) (xs : Array UInt8) (b k : Nat) :=
  run (stage t m) (!m) k (start xs b)

theorem same_run (t m xs b k) :
    runStage t m xs b k = run t.program true k (start xs b) := by
  cases m
  · rfl
  · exact meter_agrees ..

theorem correspond (t : Tool) (xs : Array UInt8) (b k : Nat) (m : Bool) :
    Aligned (layout t) (execute (source t) xs b k) (runStage t m xs b k) := by
  rw [same_run]
  exact simulation (validated t) xs b k

theorem from_source (t : Tool) (xs : Array UInt8) (b k n : Nat) (m : Bool) :
    let u := execute (source t) xs b k
    view (partialTick u n) =
      observe (partialBlock (stage t m) (runStage t m xs b k) (boundary u.status n)) :=
  before_control (validated t) (correspond t xs b k m) n m

theorem from_air (t : Tool) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b k i : Nat) (m : Bool) :
    let u := execute (source t) xs b k
    let a := observe (partialBlock (stage t m) (runStage t m xs b k) i)
    (∃ n, view (partialTick u n) = a) ∨ view (tick u) = a := by
  have ok := ((all_tools t xs hx b).1 (k+1)).2.2.2.1
  rw [compose] at ok
  rw [same_run]
  exact every_prefix (validated t) (simulation (validated t) xs b k) ok i m

theorem safe_view {u s} (eq : view u = observe s) (good : ¬Failed s) :
    u.status ≠ .fault ∧ u.status ≠ .noSpace ∧ u.world = s.world := by
  rcases u with ⟨us,v,w⟩
  rcases s with ⟨phase,r,w'⟩
  cases phase <;> cases us <;> simp_all [Failed,view,observe]

theorem statement {t s} (air : BufferCore.Claims t s) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b k n : Nat) :
    let u := partialTick (execute (source t) xs b k) n
    Legal xs b u.world ∧ Protected xs b u.world ∧ u.status ≠ .fault ∧
    u.status ≠ .noSpace ∧ u.world.heap.top ≤ t.ptr xs + xs.size ∧
    t.ptr xs + xs.size ≤ 10240 := by
  let i := boundary (execute (source t) xs b k).status n
  obtain ⟨legal,secure,ok⟩ := air.instructions xs hx b k i true
  obtain ⟨a,b',same⟩ := safe_view (from_source t xs b k n true) ok
  dsimp only
  rw [same]
  exact ⟨legal,secure,a,b',air.allocation xs hx b k i true⟩

def Result (t : Tool) (xs : Array UInt8) (b k : Nat) : Prop :=
  let u := execute (source t) xs b k
  if t.cost xs ≤ b then
    ∃ v, u.status = .done v ∧ output u.world.heap v = some (t.answer xs) ∧
      v.toNat = 4294967296 * t.ptr xs + xs.size ∧ u.world.fuel + t.cost xs = b ∧
      u.world.heap.top = t.ptr xs + xs.size ∧ u.world.heap.top ≤ 10240
  else
    let full := execute (source t) xs (t.cost xs) k
    u.status = .denied ∧ u.world.fuel = 0 ∧
      replay xs b (.refused :: strip (t.cost xs-b) full.world.log) = some u.world

theorem returned {l u s v} (rel : Aligned l u s) (done : s.phase = .done v) :
    u.status = .done v := by cases rel <;> simp_all

theorem denied {l u s} (rel : Aligned l u s) (stop : s.phase = .refused) :
    u.status = .denied := by cases rel <;> simp_all

theorem completion {t s} (air : BufferCore.Claims t s) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b k : Nat) (hk : t.clock xs ≤ k) : Result t xs b k := by
  have h := air.execution xs hx b k hk
  have rel := correspond t xs b k true
  have current := congrArg Prod.snd (aligned_view rel)
  have funded := congrArg Prod.snd (aligned_view (correspond t xs (t.cost xs) k true))
  simp only [view,observe] at current funded
  unfold Result
  dsimp only at h ⊢
  rw [current,funded]
  split
  · rename_i enough
    rw [if_pos enough] at h
    obtain ⟨v,done,rest⟩ := h
    exact ⟨v,returned rel done,rest⟩
  · rename_i low
    rw [if_neg low] at h
    exact ⟨denied rel h.1,h.2⟩

end BufferTyped
