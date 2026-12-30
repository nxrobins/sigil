import HttpHost.Watch

namespace HttpHost
open KeyValue (Input Resource Stage Bytes output)

structure View where
  code : Int
  after : Input
  deriving Repr, DecidableEq

/-- Work and slot status are private. A reservation attempt includes the
    pre-reservation clone of all grants. A worker may outlive this reply. -/
structure Receipt where
  slot : Option Slot
  work : Option Work
  delivery : Option Stage
  visible : View
  deriving Repr, DecidableEq

def reject (i : Input) (code : Int) (slot : Option Slot := none) : Receipt :=
  ⟨slot,none,none,⟨code,i⟩⟩

def settle (i : Input) (r : Resource) (t : Nat) (w : Work) : Receipt :=
  match watch t w with
  | .deny code => ⟨some .held,some w,none,⟨code,i⟩⟩
  | .pass bs =>
    let out := output i r bs
    ⟨some .held,some w,some out.stage,⟨out.value,out.after⟩⟩

def serve (p : Parser) (g : Policy) (c : Call) (v : Peer) (s : Schedule)
    (r : Resource) : Receipt :=
  match prepare p g c with
  | .deny e => reject c.input e
  | .pass q =>
    if reserve s = .held then settle c.input r s.timely (run p g.net v 6 0 q)
    else reject c.input (-502) (some (reserve s))

theorem refused {p g c e} (h : prepare p g c = .deny e) (v s r) :
    serve p g c v s r = reject c.input e := by simp [serve,h]

theorem no_worker {p g c q s} (h : prepare p g c = .pass q)
    (blocked : s.previous ≥ 64 ∨ s.spawn = false) (v r) :
    serve p g c v s r = reject c.input (-502) (some (reserve s)) := by
  have denied : reserve s ≠ .held := by rw [ne_eq,slot_held]; grind
  simp [serve,h,denied]

theorem admitted {p g c q s} (h : prepare p g c = .pass q)
    (ok : reserve s = .held) (v r) :
    serve p g c v s r = settle c.input r s.timely (run p g.net v 6 0 q) := by
  simp [serve,h,ok]

theorem worker {p g c v s r w} : (serve p g c v s r).work = some w ↔
    reserve s = .held ∧ ∃ q, prepare p g c = .pass q ∧ w = run p g.net v 6 0 q := by
  unfold serve
  split
  · simp_all [reject]
  · split
    · unfold settle
      split <;> simp_all [eq_comm]
    · simp_all [reject]

theorem every_prefix {p g c v s r w xs}
    (h : (serve p g c v s r).work = some w) (sub : xs <+: w.requests) :
    xs.length ≤ 6 ∧ (∀ a ∈ xs, Authorized g.net a.url a.method) ∧
    (∀ a ∈ xs.drop 1, a.fields = []) := by
  obtain ⟨_,q,hq,rfl⟩ := worker.mp h
  refine ⟨Nat.le_trans sub.length_le (budget ..).2,
    prefix_safe (granted hq).1 sub,?_⟩
  have ht := empty_tail p g.net v 6 0 q
  obtain ⟨tail,eq⟩ := sub
  rw [← eq] at ht
  cases xs with
  | nil => simp
  | cons a xs =>
    simp only [List.cons_append,List.drop_succ_cons,List.drop_zero,List.mem_append] at ht
    exact fun b hb => ht b (Or.inl hb)

theorem detached {p g c v s r w} (h : (serve p g c v s r).work = some w)
    (stop : s.timely ≤ w.beats ∨ w.done = none) :
    serve p g c v s r = ⟨some .held,some w,none,⟨-502,c.input⟩⟩ := by
  obtain ⟨ok,q,hq,rfl⟩ := worker.mp h
  rw [admitted hq ok]
  rcases stop with late | empty
  · simp [settle,timeout late]
  · simp [settle,missing_done empty]

theorem independent_worker {p g c v s r w} (h : (serve p g c v s r).work = some w)
    (t r') : (serve p g c v {s with timely := t} r').work = some w := by
  have ok := worker.mp h
  apply worker.mpr
  exact ok

theorem reply {p g c v s r w a} (h : (serve p g c v s r).work = some w)
    (done : w.done = some a) (fast : w.beats < s.timely) :
    serve p g c v s r =
      match a with
      | .deny code => ⟨some .held,some w,none,⟨code,c.input⟩⟩
      | .pass bs =>
        let out := output c.input r bs
        ⟨some .held,some w,some out.stage,⟨out.value,out.after⟩⟩ := by
  obtain ⟨ok,q,hq,rfl⟩ := worker.mp h
  rw [admitted hq ok]
  unfold settle
  rw [timely done fast]
  cases a <;> rfl

end HttpHost
