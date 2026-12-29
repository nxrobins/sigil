import HostSources.RandomGuest

namespace HostSources
open KeyValue (Input)

inductive Source where
  | none | external | deterministic
  deriving DecidableEq, Repr

def kind : Generator → Source
  | .denied => .none
  | .live => .external
  | .fixed _ => .deterministic

theorem preserved (g i s a) : kind (draw g i s a).next = kind g := by
  rw [progressed]
  cases g with
  | denied | live => rfl
  | fixed x => rw [progress]; split <;> rfl

/-- A history can have arbitrarily many completed calls and a last
    pending prefix. After a negative reply the guest may still continue. -/
abbrev Request := Int32 × Service

def resume (g : Generator) (i : Input) : List Request → Generator × Input
  | [] => (g,i)
  | (a,s) :: rest =>
    let first := draw g i s a
    resume first.next first.after rest

def debit (a : Int32) :=
  if 0 < a.toInt ∧ a.toInt ≤ cap then count a.toInt.toNat else 0

def total (xs : List Request) := (xs.map fun x => debit x.1).sum

theorem session (g i xs) : kind (resume g i xs).1 = kind g := by
  induction xs generalizing g i with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,s⟩ := head
    rw [resume,ih,preserved]

theorem seeded_session (x i xs) :
    (resume (.fixed x) i xs).1 = .fixed (advance (total xs) x) := by
  induction xs generalizing x i with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,s⟩ := head
    have h : (draw (.fixed x) i s a).next = .fixed (advance (debit a) x) := by
      rw [progressed,progress,debit]
      split <;> rfl
    rw [resume,h,ih,show total ((a,s) :: tail) = debit a + total tail by simp [total],
        (append_state ..).1]

def Authorized (g : Grants) (a : Int32) (j : List Action) :=
  (∀ n, Action.request n ∈ j →
    (g.random ≠ [] ∧ ∀ x ∈ g.random, x = none) ∧ Allowed a ∧ n = a.toInt.toNat) ∧
  (∀ n, Action.words n ∈ j →
    (∃ x k tail, x ≠ 0 ∧ g.random = List.replicate k none ++ some x :: tail) ∧
      Allowed a ∧ n = count a.toInt.toNat)

theorem session_cut {g : Grants} (ok : valid g = true) (i xs a s j)
    (part : j <+: (draw (resume (choose g.random) i xs).1
      (resume (choose g.random) i xs).2 s a).log) : Authorized g a j := by
  have same := session (choose g.random) i xs
  have legal := every_cut part
  constructor
  · intro n mem
    obtain ⟨live,good,len⟩ := (authority legal).1 mem
    rw [live] at same
    have e : choose g.random = .live := by
      cases tag : choose g.random <;> simp_all only [kind,reduceCtorEq]
    exact ⟨(live_iff ..).mp e,good,len⟩
  · intro n mem
    obtain ⟨⟨x,eq⟩,good,len⟩ := (authority legal).2 mem
    rw [eq] at same
    refine ⟨?_,good,len⟩
    cases tag : choose g.random with
    | live | denied => rw [tag] at same; contradiction
    | fixed seed =>
      obtain ⟨k,t,order⟩ := (first_fixed ..).mp tag
      exact ⟨seed,k,t,initial_nonzero ok tag,order⟩

/-- The second execution reselects its seed from immutable grants.
    Its guest memory, arguments and service schedule may all be new. -/
def fresh (g : Grants) (i : Input) (xs : List Request) :=
  if valid g then some (resume (choose g.random) i xs) else none

theorem restarted {g : Grants} {x} (ok : valid g = true)
    (h : choose g.random = .fixed x) (i j previous later) :
    (fresh g i previous).map Prod.fst = some (.fixed (advance (total previous) x)) ∧
    (fresh g j later).map Prod.fst = some (.fixed (advance (total later) x)) := by
  simp only [fresh,ok,if_true,h,Option.map,seeded_session]
  exact ⟨trivial,trivial⟩

end HostSources
