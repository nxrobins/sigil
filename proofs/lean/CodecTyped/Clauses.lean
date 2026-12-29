import CodecTyped.Machine

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

deriving instance ReflBEq, LawfulBEq for Key

abbrev Fact := Key × Nat × Nat
abbrev Facts := List Fact

def claims (k : Key) (cs : Clauses) : Facts := cs.map (k,·)

def Expr.needs : Expr → Facts
  | .get k cs => claims k cs
  | .num _ => []
  | .bin _ l r => l.needs ++ r.needs
  | .call e | .load e | .alloc e => e.needs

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
  | .lit x _ | .copy x _ | .load x _ | .call x .. | .alloc x _ | .bin _ x .. =>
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
  exact ⟨value,by simp [put,bne_iff_ne.mp ne,eq],ok⟩

theorem holdStore {fs pc v w u}
    (h : Holds ⟨.live pc,v,w⟩ fs) : Holds ⟨.live pc,v,u⟩ fs :=
  fun _ _ => h pc rfl

theorem preserve {fs s} (h : Holds s fs) (call : Target) (o : Op) :
    Holds (perform call false s o) (keep fs o) := by
  rcases s with ⟨p,v,w⟩
  cases p with
  | live pc =>
    cases o <;> simp only [perform,act,evaluate,keep,charge]
    all_goals repeat' first
      | exact holdWrite h
      | exact holdStore h
      | (solve | simp [Holds,fault])
      | split
    all_goals
      rename_i eq
      simp [Option.bind_eq_some_iff] at eq
      repeat' obtain ⟨_,eq⟩ := eq
      subst_vars
      exact holdWrite h
  | _ => cases o <;> simp [Holds,perform,act]

theorem survives {fs s} (h : Holds s fs) (t : Tool) (ops : List Op) :
    Holds (eval t s ops) (after fs ops) := by
  induction ops generalizing fs s with
  | nil => exact h
  | cons o l ih => exact ih (preserve h _ o)

def valid (fs : Facts) (a : List Action) (c : Control) : Bool :=
  match a with
  | [] => c.needs.all (fun p => decide (p ∈ fs))
  | x::xs => x.needs.all (fun p => decide (p ∈ fs)) && valid (after fs x.events) xs c

-- A place annotation is checked in the old environment, before the
-- assignment invalidates its binding. Tests are evaluated after actions.
def Truth (t : Tool) (s : State) (a : List Action) (c : Control) : Prop :=
  match a with
  | [] => Holds s c.needs
  | x::xs => Holds s x.needs ∧ Truth t (eval t s x.events) xs c

theorem covers {s fs req} (h : Holds s fs)
    (sub : List.all req (fun p => decide (p ∈ fs)) = true) : Holds s req :=
  fewer h (fun _ mem => of_decide_eq_true (List.all_eq_true.mp sub _ mem))

theorem valid_truth {s fs a c} (t : Tool) (h : Holds s fs)
    (check : valid fs a c = true) : Truth t s a c := by
  induction a generalizing fs s with
  | nil => exact covers h check
  | cons x xs ih =>
    simp only [valid,Bool.and_eq_true] at check
    exact ⟨covers h check.1,ih (survives h t _) check.2⟩

end Codec.Typed
