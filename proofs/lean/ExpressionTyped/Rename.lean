import ExpressionTyped.Machine

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev Links := List (Nat × Nat)

def Linked (b : Links) (v r : Regs) : Prop :=
  ∀ x i, (x,i) ∈ b → v x = r i

-- Forget both overwritten names and reused slots. Only a surviving
-- pair can be used by a later operand or carried to a successor.
def install (b : Links) (x i : Nat) :=
  (x,i) :: b.filter (fun p => p.1 != x && p.2 != i)

theorem installed {b v r} (h : Linked b v r) (x i : Nat) (n : Word) :
    Linked (install b x i) (put v x n) (put r i n) := by
  intro y j mem
  rcases List.mem_cons.mp mem with eq|old
  · cases eq; simp [BufferCore.put]
  simp only [List.mem_filter,Bool.and_eq_true,bne_iff_ne] at old
  simp [BufferCore.put,old.2.1,old.2.2,h y j old.1]

def fitsBase (b : Links) : BufferCore.Op → BufferCore.Op → Option Links
  | .lit x n,.lit i m => if n = m then some (install b x i) else none
  | .copy x a,.copy i j | .load x a,.load i j | .alloc x a,.alloc i j
    => if (a,j) ∈ b then some (install b x i) else none
  | .bin op x a z,.bin op' i j k =>
    if op = op' ∧ (a,j) ∈ b ∧ (z,k) ∈ b then some (install b x i) else none
  | .store x a,.store i j => if (x,i) ∈ b ∧ (a,j) ∈ b then some b else none
  | .pay,.pay => some b
  | _,_ => none

def fits (b : Links) : Op → Op → Option Links
  | .base x,.base y => fitsBase b x y
  | .extra op x a z,.extra op' i j k =>
    if op = op' ∧ (a,j) ∈ b ∧ (z,k) ∈ b then some (install b x i) else none
  | _,_ => none

def line : Links → List Op → List Op → Option Links
  | b,[],[] => some b
  | b,o::l,p::r => (fits b o p).bind fun f => line f l r
  | _,_,_ => none

-- The slots of a stopped machine are not observable. Its phase, private
-- memory, input, log and remaining credit must all still agree.
inductive Pair (b : Links) : State → State → Prop where
  | live {v r i} (w : World) (h : Linked b v r) :
      Pair b ⟨.live 0,v,w⟩ ⟨.live i,r,w⟩
  | dead {p v r} (w : World) (h : ∀ i, p ≠ .live i) :
      Pair b ⟨p,v,w⟩ ⟨p,r,w⟩

theorem still {p : Phase} (stop : ∀ i, p ≠ .live i)
    (r w op) : exec ⟨p,r,w⟩ op = ⟨p,r,w⟩ := by
  cases p with
  | live i => exact False.elim (stop i rfl)
  | _ => cases op <;> rfl

theorem inert {p : Phase} (stop : ∀ i, p ≠ .live i)
    (r w ops) : List.foldl (exec) ⟨p,r,w⟩ ops = ⟨p,r,w⟩ := by
  induction ops with
  | nil => rfl
  | cons o l ih => rw [List.foldl_cons,still stop,ih]

theorem whenTrue {p : Prop} [Decidable p] {x y : Links} :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  by_cases h : p <;> simp [h]

theorem baseStep {b b' v r i w o p} (rel : Linked b v r)
    (chk : fitsBase b o p = some b') :
    Pair b' (BufferCore.exec ⟨.live 0,v,w⟩ o) (BufferCore.exec ⟨.live i,r,w⟩ p) := by
  cases o <;> cases p <;> simp only [fitsBase,whenTrue,Option.some.injEq,reduceCtorEq] at chk
  case lit.lit =>
    obtain ⟨rfl,rfl⟩ := chk
    exact .live _ (installed rel _ _ _)
  case copy.copy =>
    obtain ⟨eq,rfl⟩ := chk
    simp only [BufferCore.exec,rel _ _ eq]
    split
    · exact .live _ (installed rel _ _ _)
    exact .dead _ (by simp)
  case bin.bin =>
    obtain ⟨⟨rfl,h1,h2⟩,rfl⟩ := chk
    simp only [BufferCore.exec,rel _ _ h1,rel _ _ h2]
    split
    · exact .live _ (installed rel _ _ _)
    exact .dead _ (by simp)
  case load.load =>
    obtain ⟨eq,rfl⟩ := chk
    simp only [BufferCore.exec,rel _ _ eq]
    repeat' first | exact Pair.live _ (installed rel _ _ _) | exact Pair.dead _ (by simp) | split
  case alloc.alloc =>
    obtain ⟨eq,rfl⟩ := chk
    simp only [BufferCore.exec,rel _ _ eq]
    repeat' first | exact Pair.live _ (installed rel _ _ _) | exact Pair.dead _ (by simp) | split
  case store.store =>
    obtain ⟨⟨h1,h2⟩,rfl⟩ := chk
    simp only [BufferCore.exec,rel _ _ h1,rel _ _ h2]
    repeat' first | exact Pair.live _ rel | exact Pair.dead _ (by simp) | split
  case pay.pay =>
    subst b'
    simp only [BufferCore.exec]
    split
    · exact .dead _ (by simp)
    exact .live _ rel

theorem operation {b b' u s o p} (h : Pair b u s) (chk : fits b o p = some b') :
    Pair b' (exec u o) (exec s p) := by
  cases h with
  | dead w stop =>
    rw [still stop,still stop]
    exact .dead w stop
  | @live v r i w rel =>
    cases o <;> cases p <;> simp only [fits,whenTrue,reduceCtorEq] at chk
    case base.base => exact baseStep rel chk
    case extra.extra =>
      obtain ⟨⟨rfl,h1,h2⟩,rfl⟩ := chk
      simp only [exec,extraValue,rel _ _ h1,rel _ _ h2]
      split
      · exact .live _ (installed rel _ _ _)
      exact .dead _ (by simp)

theorem paired {b b' u s l r} (h : Pair b u s)
    (chk : line b l r = some b') :
    Pair b' (l.foldl exec u) (r.foldl exec s) := by
  induction l generalizing b u s r with
  | nil =>
    cases r <;> simp [line] at chk
    subst b'; exact h
  | cons o l ih =>
    cases r with
    | nil => simp [line] at chk
    | cons p r =>
      cases f : fits b o p <;> simp [line,f] at chk
      exact ih (r := r) (u := exec u o) (s := exec s p)
          (operation h f) chk

theorem lineCut {b b' u s l r} (h : Pair b u s)
    (chk : line b l r = some b') (i : Nat) :
    ∃ f, Pair f ((l.take i).foldl exec u)
      ((r.take i).foldl exec s) := by
  induction i generalizing b u s l r with
  | zero => exact ⟨b,h⟩
  | succ i ih =>
    cases l with
    | nil =>
      cases r <;> simp [line] at chk
      exact ⟨b,h⟩
    | cons o l =>
      cases r with
      | nil => simp [line] at chk
      | cons p r =>
        cases f : fits b o p <;> simp [line,f] at chk
        exact ih (r := r) (u := exec u o) (s := exec s p)
          (operation h f) chk

end ExpressionTyped
