import DirectCalls.Closure

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Ticket where
  client : Fn
  cells : List (Nat × Option Definition)
deriving DecidableEq, Repr

def snapshot (g : Graph) (f : Fn) : Ticket :=
  ⟨f,(keys g (refs f)).eraseDups.map fun i => (i,g[i]?)⟩

def current (g : Graph) (f : Fn) (ticket : Ticket) := decide (ticket = snapshot g f)

def Unchanged (g u : Graph) (roots : List Nat) :=
  ∀ i, Reaches g roots i → g[i]? = u[i]?

theorem pad (g : Graph) (n) (ge : g.length ≤ n) (work) :
    sweep g n work = keys g work := by
  induction n with
  | zero =>
    have h : g.length = 0 := by omega
    simp [keys,h]
  | succ n ih =>
    by_cases h : n < g.length
    · have e : g.length = n+1 := by omega
      rw [keys,e]
    rw [sweep]
    have nil : children g n = [] := by simp [children,List.getElem?_eq_none (by omega : g.length ≤ n)]
    simp only [nil,List.nil_append,ite_self]
    exact ih (by omega)

theorem stable_work {g u roots} (eq : Unchanged g u roots)
    (n work) (old : ∀ i ∈ work, Reaches g roots i) :
    sweep g n work = sweep u n work := by
  induction n generalizing work with
  | zero => rfl
  | succ n ih =>
    rw [sweep,sweep]
    by_cases mem : n ∈ work
    · have same : children g n = children u n := by
        unfold children
        rw [eq n (old n mem)]
      rw [if_pos mem,if_pos mem,←same]
      apply ih
      intro i hi
      rcases List.mem_append.mp hi with edge|known
      · exact .edge (old _ mem) edge
      exact old _ known
    rw [if_neg mem,if_neg mem]
    exact ih _ old

theorem stable_keys {g u roots} (eq : Unchanged g u roots) :
    keys g roots = keys u roots := by
  rw [←pad g _ (Nat.le_max_left g.length u.length),←pad u _ (Nat.le_max_right g.length u.length)]
  exact stable_work eq _ _ fun _ m => .initial m

theorem cell {g f i d} (ord : Ordered g) :
    (i,d) ∈ (snapshot g f).cells ↔ Reaches g (refs f) i ∧ g[i]? = d := by
  simp [snapshot,member ord]
  constructor
  · rintro ⟨_,h,rfl,z⟩
    exact ⟨h,z⟩
  exact fun h => ⟨i,h.1,rfl,h.2⟩

theorem reuse_iff {g u f p} (ord : Ordered g) (next : Ordered u) :
    current u p (snapshot g f) = true ↔ p = f ∧ Unchanged g u (refs f) := by
  simp only [current,decide_eq_true_eq]
  constructor
  · intro same
    have h : f = p := congrArg Ticket.client same
    subst p
    refine ⟨rfl,fun i path => ?_⟩
    have here := (cell ord).mpr (And.intro path rfl)
    rw [same] at here
    exact ((cell next).mp here).2.symm
  rintro ⟨rfl,ok⟩
  unfold snapshot
  rw [←stable_keys ok]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [ok i ((member ord).mp (List.mem_eraseDups.mp hi))]

theorem invalidated {g u f p i} (ord : Ordered g) (next : Ordered u)
    (path : Reaches g (refs f) i) (changed : g[i]? ≠ u[i]?) :
    current u p (snapshot g f) = false := by
  cases eq : current u p (snapshot g f) with
  | false => rfl
  | true => exact (changed (((reuse_iff ord next).mp eq).2 i path)).elim

end DirectCalls
