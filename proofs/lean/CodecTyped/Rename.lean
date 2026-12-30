import CodecTyped.Machine

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Links := List (Nat × Nat)

def Linked (b : Links) (v r : Regs) : Prop :=
  ∀ x i, (x,i) ∈ b → v x = r i

-- Forget both overwritten names and reused slots. Only a surviving
-- pair can be used by a later operand or carried to a successor.
def install (b : Links) (x i : Nat) :=
  (x,i) :: b.filter (fun p => p.1 != x && p.2 != i)

theorem installed {b v r} (h : Linked b v r) (x i n : Nat) :
    Linked (install b x i) (put v x n) (put r i n) := by
  intro y j mem
  rcases List.mem_cons.mp mem with eq|old
  · cases eq; simp [put]
  simp only [List.mem_filter,Bool.and_eq_true,bne_iff_ne] at old
  simp [put,old.2.1,old.2.2,h y j old.1]

def fits (b : Links) : Op → Op → Option Links
  | .lit x n,.lit i m => if n = m then some (install b x i) else none
  | .copy x a,.copy i j | .load x a,.load i j | .alloc x a,.alloc i j
    => if (a,j) ∈ b then some (install b x i) else none
  | .call x f a,.call i g j =>
    if f = 0 ∧ g = 0 ∧ (a,j) ∈ b then some (install b x i) else none
  | .bin op x a z,.bin op' i j k =>
    if op = op' ∧ (a,j) ∈ b ∧ (z,k) ∈ b then some (install b x i) else none
  | .store x a,.store i j => if (x,i) ∈ b ∧ (a,j) ∈ b then some b else none
  | .pay,.pay => some b
  | _,_ => none

def line : Links → List Op → List Op → Option Links
  | b,[],[] => some b
  | b,o::l,p::r => (fits b o p).bind fun f => line f l r
  | _,_,_ => none

-- The slots of a stopped machine are not observable. Its phase, private
-- memory, input, log and remaining credit must all still agree.
inductive Pair (b : Links) : State → State → Prop where
  | live {v r i} (w : Store) (h : Linked b v r) :
      Pair b ⟨.live 0,v,w⟩ ⟨.live i,r,w⟩
  | dead {p v r} (w : Store) (h : ∀ i, p ≠ .live i) :
      Pair b ⟨p,v,w⟩ ⟨p,r,w⟩

theorem still {p : Phase} (stop : ∀ i, p ≠ .live i) (call : Target)
    (r w op) : perform call false ⟨p,r,w⟩ op = ⟨p,r,w⟩ := by
  cases p with
  | live i => exact False.elim (stop i rfl)
  | _ => rfl

theorem inert {p : Phase} (stop : ∀ i, p ≠ .live i) (call : Target)
    (r w ops) : List.foldl (perform call false) ⟨p,r,w⟩ ops = ⟨p,r,w⟩ := by
  induction ops with
  | nil => rfl
  | cons o l ih => rw [List.foldl_cons,still stop,ih]

theorem lit {b v r} (h : Linked b v r) (call : Target) (w i x j n) :
    Pair (install b x j)
      (act call ⟨.live 0,v,w⟩ (.lit x n))
      (act call ⟨.live i,r,w⟩ (.lit j n)) := by
  by_cases hn : n < 2^63
  · simp only [act,evaluate,hn,↓reduceIte]
    exact .live w (installed h x j n)
  simp only [act,evaluate,hn,↓reduceIte,fault]
  exact .dead w (by simp)

theorem scalar {b v r} (h : Linked b v r) (call : Target) (w i op x j a u z k)
    (l : (a,u) ∈ b) (m : (z,k) ∈ b) :
    Pair (install b x j)
      (act call ⟨.live 0,v,w⟩ (.bin op x a z))
      (act call ⟨.live i,r,w⟩ (.bin op j u k)) := by
  simp only [act,evaluate,h a u l,h z k m]
  cases r u <;> cases r k <;> simp [fault]
  all_goals try exact .dead w (by simp)
  rename_i p q
  cases compute op p q with
  | none => exact .dead w (by simp)
  | some n => exact .live w (installed h x j n)

theorem whenTrue {p : Prop} [Decidable p] {x y : Links} :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  by_cases h : p <;> simp [h]

theorem operation {b b' u s o p} (call : Target) (h : Pair b u s)
    (chk : fits b o p = some b') :
    Pair b' (perform call false u o) (perform call false s p) := by
  cases h with
  | dead w stop =>
    rw [still stop,still stop]
    exact .dead w stop
  | @live v r i w rel =>
    cases o <;> cases p <;> simp only [fits,whenTrue,Option.some.injEq,reduceCtorEq] at chk
    case lit.lit =>
      obtain ⟨rfl,rfl⟩ := chk
      exact lit rel call w i _ _ _
    case copy.copy =>
      obtain ⟨eq,rfl⟩ := chk
      simp only [perform,act,evaluate,rel _ _ eq]
      rename_i x a j k
      cases r k with
      | none => exact .dead w (by simp)
      | some n => exact .live w (installed rel x j n)
    case bin.bin =>
      obtain ⟨⟨rfl,h1,h2⟩,rfl⟩ := chk
      exact scalar rel call w i _ _ _ _ _ _ _ h1 h2
    case load.load =>
      obtain ⟨eq,rfl⟩ := chk
      simp only [perform,act,rel _ _ eq]
      repeat' first | exact Pair.live _ (installed rel _ _ _) | exact Pair.dead _ (by simp) | split
    case alloc.alloc =>
      obtain ⟨eq,rfl⟩ := chk
      simp only [perform,act,rel _ _ eq]
      repeat' first | exact Pair.live _ (installed rel _ _ _) | exact Pair.dead _ (by simp) | split
    case store.store =>
      obtain ⟨⟨h1,h2⟩,rfl⟩ := chk
      simp only [perform,act,rel _ _ h1,rel _ _ h2]
      repeat' first | exact Pair.live _ rel | exact Pair.dead _ (by simp) | split
    case call.call =>
      obtain ⟨⟨rfl,rfl,eq⟩,rfl⟩ := chk
      simp only [perform,act,rel _ _ eq]
      repeat' first | exact Pair.live _ (installed rel _ _ _) | exact Pair.dead _ (by simp) | split
    case pay.pay =>
      subst b'
      simp only [perform,act,charge]
      split
      · exact .dead _ (by simp)
      exact .live _ rel

theorem paired {b b' u s l r} (call : Target) (h : Pair b u s)
    (chk : line b l r = some b') :
    Pair b' (l.foldl (perform call false) u) (r.foldl (perform call false) s) := by
  induction l generalizing b u s r with
  | nil =>
    cases r <;> simp [line] at chk
    subst b'; exact h
  | cons o l ih =>
    cases r with
    | nil => simp [line] at chk
    | cons p r =>
      cases f : fits b o p <;> simp [line,f] at chk
      exact ih (r := r) (u := perform call false u o) (s := perform call false s p)
          (operation call h f) chk

theorem lineCut {b b' u s l r} (call : Target) (h : Pair b u s)
    (chk : line b l r = some b') (i : Nat) :
    ∃ f, Pair f ((l.take i).foldl (perform call false) u)
      ((r.take i).foldl (perform call false) s) := by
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
        exact ih (r := r) (u := perform call false u o) (s := perform call false s p)
          (operation call h f) chk

end Codec.Typed
