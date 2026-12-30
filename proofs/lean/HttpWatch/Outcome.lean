import HttpWatch.Paths
import HttpWatch.Progress

namespace HttpWatch
open HttpHost Listing

structure Exit where
  mode : Mode
  outcome : Answer
  received : Nat
  deriving DecidableEq, Repr

/-- The receive decision is internal. Only a complete caller path
    ending at bb38 releases a wrapper result. -/
def releaseAt (g : Graph) (e : Exit) (vs : List Nat) : Option Answer := do
  let actual ← route g e.mode
  guard (vs = actual)
  return e.outcome

def close : Rx → Option Exit
  | .closed n s =>
    if h : n < 7 then
      let k : Fin 7 := ⟨n,h⟩
      match s with
      | .done a => some ⟨.reply k,a,n+1⟩
      | _ => some ⟨.error k,.deny (-502),n⟩
    else none
  | _ => none

def resolve (a : Admission) (j : Job) (xs : List Event) : Option Exit := do
  let p ← a.admit
  match reserve (a.schedule 0) with
  | .held => close (← replay j a.ticket ⟨p,[],.starting⟩ xs).rx
  | .full => if xs.isEmpty then some ⟨.full,.deny (-502),0⟩ else none
  | .failed => if xs.isEmpty then some ⟨.failed,.deny (-502),0⟩ else none

theorem delivered {e vs a} : releaseAt graph e vs = some a ↔
    vs = blocks e.mode ∧ a = e.outcome := by
  by_cases h : vs = blocks e.mode <;> simp [releaseAt,(Listing.exact e.mode).1,guard,h,eq_comm]
  intro h'
  contradiction

theorem withheld {e vs} (short : vs.length < (blocks (Exit.mode e)).length) :
    releaseAt graph e vs = none := by
  have ne : vs ≠ blocks e.mode := fun h => by simp [h] at short
  simp [releaseAt,(Listing.exact e.mode).1,guard,ne]

theorem final_block {a j xs e} (ok : resolve a j xs = some e) :
    (blocks e.mode).getLast? = some 38 ∧ e.mode ≠ .exhausted := by
  unfold resolve at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨p,_,ok⟩ := ok
  split at ok
  · simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨u,_,ok⟩ := ok
    unfold close at ok
    split at ok
    · split at ok
      · split at ok <;> cases ok <;> simp [blocks,Listing.finish]
      · contradiction
    · contradiction
  · split at ok <;> cases ok; decide
  · split at ok <;> cases ok; decide

theorem mail_order {s j i} (h : State.Valid s j i) : s.rx.consumed <+: mail j.work := by
  rw [← (transcript j).1]
  exact h.2.2.2.trans (sub_map message h.2.2.1)

theorem completed {s j i e} (h : State.Valid s j i) (ok : close s.rx = some e) :
    s.rx.reply = some e.outcome ∧ s.rx.consumed.length = e.received ∧
    watch e.received j.work = e.outcome ∧
    ∃ n reason, s.rx = .closed n reason ∧ ∃ k : Fin 7, k.val = n ∧
      e.mode = completion k reason ∧ route graph e.mode = some (blocks e.mode) := by
  have part := mail_order h
  have bound := max_hops j
  have pair : s.rx.reply = some e.outcome ∧ s.rx.consumed.length = e.received := by
    cases r : s.rx <;> rw [r] at ok <;> try contradiction
    rename_i n reason
    cases reason <;> simp [close] at ok <;>
      obtain ⟨_,rfl⟩ := ok <;> simp [Rx.reply,Rx.consumed,Rx.reason,Rx.hops]
  refine ⟨pair.1,pair.2,pair.2 ▸ agrees part bound pair.1,?_⟩
  cases r : s.rx <;> rw [r] at ok <;> try contradiction
  rename_i n reason
  obtain ⟨k,eq,_,_,_,_⟩ := terminal part bound r
  refine ⟨n,reason,rfl,k,eq,?_,(Listing.exact _).1⟩
  cases reason <;> simp [close] at ok <;>
    obtain ⟨_,rfl⟩ := ok <;> simp [completion,Fin.ext_iff,eq]

end HttpWatch
