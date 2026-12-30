import BufferTyped.Simulation

namespace BufferTyped
open BufferCore

structure Capture where
  typed : List Nat
  desugared : List Nat
  air : Sections

/-- Closed selection. The operational checker alone does not validate
    lexical scoping, slot types, unreachable blocks or merge metadata. -/
def matchesCapture (t : Tool) (s : Capture) :=
  decide (s.typed = encode (source t) ∧ s.desugared = s.typed) &&
    matchesTool t s.air && wellScoped (source t) && safe [] (source t) &&
    validates (source t) t.program (layout t)

theorem selected {t s} (ok : matchesCapture t s = true) :
    s.typed = encode (source t) ∧ s.desugared = s.typed ∧ matchesTool t s.air = true := by
  simp only [matchesCapture,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2⟩

theorem unambiguous {x y a b} (l : matchesCapture x a = true) (r : matchesCapture y b = true)
    (same : a.air = b.air) : x = y ∧ a = b := by
  obtain ⟨t,d,air⟩ := selected l
  obtain ⟨u,e,air'⟩ := selected r
  rw [same] at air
  have eq := BufferCore.unique air air'
  subst y
  cases a
  cases b
  simp_all

/-- All claims start at the fixed typed words. The compiler, projection
    and association between the supplied stages remain trusted. -/
structure Evidence (t : Tool) (s : Capture) : Prop where
  images : s.typed = encode (source t) ∧ s.desugared = s.typed
  scope : wellScoped (source t) = true ∧ safe [] (source t) = true
  checked : validates (source t) t.program (layout t) = true
  air : BufferCore.Claims t s.air
  steps : ∀ xs b k m, Aligned (layout t) (execute (source t) xs b k) (runStage t m xs b k)
  guards : ∀ xs b k n c, (execute (source t) xs b k).status = .live c →
    Holds (partialTick (execute (source t) xs b k) n).locals (top (paths (source t) xs b k))
  actions : ∀ xs b k n m,
    let u := execute (source t) xs b k
    view (partialTick u n) =
      observe (partialBlock (stage t m) (runStage t m xs b k) (boundary u.status n))
  instructions : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b k i m,
    let u := execute (source t) xs b k
    let a := observe (partialBlock (stage t m) (runStage t m xs b k) i)
    (∃ n, view (partialTick u n) = a) ∨ view (tick u) = a
  memory : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b k n,
    let u := partialTick (execute (source t) xs b k) n
    Legal xs b u.world ∧ Protected xs b u.world ∧ u.status ≠ .fault ∧
    u.status ≠ .noSpace ∧ u.world.heap.top ≤ t.ptr xs + xs.size ∧
    t.ptr xs + xs.size ≤ 10240
  result : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b k, t.clock xs ≤ k → Result t xs b k

theorem sound {t s} (h : matchesCapture t s = true) : Evidence t s := by
  obtain ⟨first,second,lower⟩ := selected h
  have air := BufferCore.sound lower
  exact ⟨⟨first,second⟩,⟨scopes t,safe_source t⟩,validated t,air,correspond t,
    path_truth (safe_source t),from_source t,from_air t,statement air,completion air⟩

end BufferTyped
