import HostSources.Policy
import HostSources.Seeded

namespace HostSources

/-- none denotes a reading before the epoch. A successful duration
    supplies elapsed whole milliseconds, truncated to signed i64. -/
abbrev Wall := Option Nat

inductive Tick where
  | enter (authorized : Bool)
  | request
  | observed (ms : Wall)
  | exit (raw : Int64)
  deriving DecidableEq, Repr

structure Reading where
  log : List Tick
  raw : Int64
  deriving DecidableEq, Repr

def epoch (w : Wall) : Int64 := Int64.ofNat (w.getD 0)

def clock (g : Grants) (w : Wall) : Reading :=
  match choose g.time with
  | .denied => ⟨[.enter false,.exit (-403)],-403⟩
  | .fixed t => ⟨[.enter true,.exit t],t⟩
  | .live => ⟨[.enter true,.request,.observed w,.exit (epoch w)],epoch w⟩

theorem clock_denied (h : g.time = []) (w) :
    clock g w = ⟨[.enter false,.exit (-403)],-403⟩ := by simp [clock,h,choose]

theorem clock_fixed {g : Grants} {k t rest}
    (h : g.time = List.replicate k none ++ some t :: rest) (w) :
    clock g w = ⟨[.enter true,.exit t],t⟩ := by
  rw [clock,(first_fixed ..).mpr ⟨k,rest,h⟩]

theorem clock_live {g : Grants} (ne : g.time ≠ []) (no : ∀ x ∈ g.time, x = none) (w) :
    clock g w = ⟨[.enter true,.request,.observed w,.exit (epoch w)],epoch w⟩ := by
  rw [clock,(live_iff ..).mpr ⟨ne,no⟩]

theorem includes_mark {α : Type} {j a b : List α} {x : α}
    (p : j <+: a ++ x :: b) (fresh : x ∉ a) (mem : x ∈ j) : a ++ [x] <+: j := by
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append a (x :: b)) with h | h
  · exact False.elim (fresh (h.subset mem))
  obtain ⟨v,rfl⟩ := h
  cases v with
  | nil => simp [fresh] at mem
  | cons y ys =>
    obtain ⟨z,hz⟩ := p
    rw [List.append_assoc] at hz
    have q := (List.cons.inj (List.append_cancel_left hz)).1
    rw [q]
    exact ⟨ys,by simp⟩

theorem clock_cut {g w j} (cut : j <+: (clock g w).log) :
    (Tick.request ∈ j → g.time ≠ [] ∧ ∀ x ∈ g.time, x = none) ∧
    (∀ t, Tick.observed t ∈ j →
      t = w ∧ [.enter true,.request,.observed t] <+: j) ∧
    (∀ t, Tick.exit t ∈ j → t = (clock g w).raw ∧ j = (clock g w).log) := by
  have done : ∀ (a : List Tick) (t), j <+: a ++ [.exit t] →
      (∀ s, Tick.exit s ∉ a) → ∀ s, Tick.exit s ∈ j → s = t ∧ j = a ++ [.exit t] := by
    intro a t pre quiet s mem
    have same := pre.subset mem
    simp [quiet] at same
    subst s
    exact ⟨rfl,pre.eq_of_length (Nat.le_antisymm pre.length_le
      (includes_mark (a:=a) (b:=[]) pre (quiet t) mem).length_le)⟩
  cases eq : choose g.time with
  | denied =>
    simp only [clock,eq] at cut ⊢
    exact ⟨fun h => by have := cut.subset h; simp at this,
      fun t h => by have := cut.subset h; simp at this,done [.enter false] _ cut (by simp)⟩
  | fixed x =>
    simp only [clock,eq] at cut ⊢
    exact ⟨fun h => by have := cut.subset h; simp at this,
      fun t h => by have := cut.subset h; simp at this,done [.enter true] _ cut (by simp)⟩
  | live =>
    simp only [clock,eq] at cut ⊢
    refine ⟨fun _ => (live_iff ..).mp eq,?_,done [.enter true,.request,.observed w] _ cut (by simp)⟩
    intro t mem
    have := cut.subset mem
    simp at this
    subst t
    exact ⟨rfl,includes_mark (a:=[Tick.enter true,.request]) (b:=[Tick.exit (epoch w)]) cut (by simp) mem⟩

theorem ambiguous :
    (clock {time := [some (-403)]} none).raw = (clock {} none).raw ∧
    (clock {time := [some (-403)]} none).log ≠ (clock {} none).log := by decide +kernel

theorem discontinuous :
    epoch none = 0 ∧ epoch (some (2^63)) = -9223372036854775808 ∧
    epoch (some (2^64)) = 0 := by decide +kernel

end HostSources
