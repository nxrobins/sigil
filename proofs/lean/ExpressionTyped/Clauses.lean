import ExpressionTyped.Machine

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def satisfies (x : Word) (f : Nat × Nat) : Bool :=
  let y := word f.2
  match f.1 with
  | 4 => x.slt y
  | 13 => decide (x = y)
  | 16 => !x.slt y
  | 17 => !y.slt x
  | 18 => y.slt x
  | 20 => decide (x ≠ y)
  | _ => false

abbrev Fact := Key × Nat × Nat
abbrev Facts := List Fact

def claims (k : Key) (cs : Clauses) : Facts := cs.map (k,·)

def Expr.needs : Expr → Facts
  | .get k cs => claims k cs
  | .num _ => []
  | .bin _ l r => l.needs ++ r.needs
  | .load e | .alloc e => e.needs

def Action.needs : Action → Facts
  | .bind _ _ e => e.needs
  | .set k _ cs e => claims k cs ++ e.needs
  | .store p d => p.needs ++ d.needs

def Control.needs : Control → Facts
  | .ret e | .branch e .. | .loop e .. => e.needs
  | _ => []

def Holds (s : State) (fs : Facts) : Prop :=
  ∀ i, s.phase = .live i → ∀ f ∈ fs, ∃ v, s.regs f.1.slot = some v ∧ satisfies v f.2 = true

def keep (fs : Facts) (op : Op) : Facts :=
  match op with
  | .base (.lit x _) | .base (.copy x _) | .base (.load x _) | .base (.alloc x _)
  | .base (.bin _ x ..) | .extra _ x .. =>
    fs.filter (fun f => f.1.slot != x)
  | _ => fs

def after (fs : Facts) (ops : List Op) := ops.foldl keep fs

theorem holds_empty (s : State) : Holds s [] := by simp [Holds]

theorem fewer {s f g} (h : Holds s f) (sub : g ⊆ f) : Holds s g :=
  fun i live p hp => h i live p (sub hp)

theorem holdWrite {fs pc v w k n u}
    (h : Holds ⟨.live pc,v,w⟩ fs) :
    Holds ⟨.live pc,put v k n,u⟩ (fs.filter fun f => f.1.slot != k) := by
  intro i _ p hp
  obtain ⟨mem,ne⟩ := List.mem_filter.mp hp
  obtain ⟨value,eq,ok⟩ := h pc rfl _ mem
  dsimp only at eq
  exact ⟨value,by simp [BufferCore.put,bne_iff_ne.mp ne,eq],ok⟩

theorem holdStore {fs pc v w u}
    (h : Holds ⟨.live pc,v,w⟩ fs) : Holds ⟨.live pc,v,u⟩ fs :=
  fun _ _ => h pc rfl

theorem preserve {fs s} (h : Holds s fs) (o : Op) :
    Holds (exec s o) (keep fs o) := by
  rcases s with ⟨p,v,w⟩
  cases p with
  | live pc =>
    cases o with
    | extra =>
      simp only [exec,keep]
      split
      · exact holdWrite h
      simp [Holds,invalid]
    | base op =>
      cases op <;> simp only [exec,BufferCore.exec,keep]
      all_goals repeat' first
        | exact holdWrite h
        | exact holdStore h
        | (solve | simp [Holds,invalid])
        | split
  | _ => cases o <;> simp [Holds,exec,BufferCore.exec]

theorem survives {fs s} (h : Holds s fs) (ops : List Op) :
    Holds (eval s ops) (after fs ops) := by
  induction ops generalizing fs s with
  | nil => exact h
  | cons o l ih => exact ih (preserve h o)

def valid (fs : Facts) (a : List Action) (c : Control) : Bool :=
  match a with
  | [] => c.needs.all (fun p => decide (p ∈ fs))
  | x::xs => x.needs.all (fun p => decide (p ∈ fs)) && valid (after fs x.events) xs c

-- A place annotation is checked in the old environment, before the
-- assignment invalidates its binding. Tests are evaluated after actions.
def Truth (s : State) (a : List Action) (c : Control) : Prop :=
  match a with
  | [] => Holds s c.needs
  | x::xs => Holds s x.needs ∧ Truth (eval s x.events) xs c

theorem covers {s fs req} (h : Holds s fs)
    (sub : List.all req (fun p => decide (p ∈ fs)) = true) : Holds s req :=
  fewer h (fun _ mem => of_decide_eq_true (List.all_eq_true.mp sub _ mem))

theorem valid_truth {s fs a c} (h : Holds s fs)
    (check : valid fs a c = true) : Truth s a c := by
  induction a generalizing fs s with
  | nil => exact covers h check
  | cons x xs ih =>
    simp only [valid,Bool.and_eq_true] at check
    exact ⟨covers h check.1,ih (survives h _) check.2⟩

end ExpressionTyped
