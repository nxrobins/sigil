import SourceShim.Routes

namespace SourceShim
open HostSources

/-- The store copies the immutable grants and caches the first deterministic
    seed. At use the wrappers query the live grant separately. -/
def first {α : Type} (xs : List (Option α)) := xs.findSome? id

def resolve {α : Type} (cached : Option α) (live : Bool) : Mode α :=
  if cached.isSome || live then
    match cached with
    | none => .live
    | some x => .fixed x
  else .denied

def selected {α : Type} (xs : List (Option α)) :=
  resolve (first xs) (xs.any Option.isNone)

theorem precedence {α : Type} (xs : List (Option α)) : selected xs = choose xs := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    cases hd with
    | some x => rfl
    | none =>
      simp only [choose,←ih,selected,first,List.findSome?,id,List.any_cons]
      cases xs.findSome? (@id (Option α)) <;> cases xs.any Option.isNone <;> rfl

def cached : Generator → Option UInt64
  | .fixed s => some s
  | _ => none

theorem at_use (g : Grants) (i history) :
    let now := (resume (selected g.random) i history).1
    resolve (cached now) (g.random.any Option.isNone) = now := by
  have keep (x : Option UInt64) (a : Bool) (y : Generator)
      (mode : kind y = kind (resolve x a)) : resolve (cached y) a = y := by
    cases x <;> cases a <;> cases y <;> first | rfl | cases mode
  exact keep (first g.random) _ _ (session (selected g.random) i history)

theorem initialized {g : Grants} (ok : valid g = true) {x} (h : first g.random = some x) :
    x ≠ 0 ∧ ∃ k tail, g.random = List.replicate k none ++ some x :: tail := by
  have mode : choose g.random = .fixed x := by rw [←precedence,selected,h]; rfl
  exact ⟨initial_nonzero ok mode,(first_fixed ..).mp mode⟩

end SourceShim
