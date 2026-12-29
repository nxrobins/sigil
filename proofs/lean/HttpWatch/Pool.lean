namespace HttpWatch

/-- Ticket number is its index in the append-only history. The raw
    SeqCst count includes increments awaiting a compensating decrement. -/
inductive Phase where
  | rejected | reserved | live | spent
  deriving DecidableEq, Repr

structure Pool where
  slots : List Phase := []
  count : Nat := 0
  deriving DecidableEq, Repr

inductive Op where
  | add (ticket previous : Nat)
  | compensate (ticket : Nat)
  | failed (ticket : Nat)
  | spawn (ticket : Nat)
  | release (ticket : Nat)
  deriving DecidableEq, Repr

def weight (f : Phase → Nat) : List Phase → Nat
  | [] => 0
  | x::xs => f x + weight f xs

def owns : Phase → Nat
  | .live | .reserved => 1
  | _ => 0

def counts : Phase → Nat
  | .spent => 0
  | _ => 1

def Pool.Safe (p : Pool) :=
  weight counts p.slots = p.count ∧ weight owns p.slots ≤ 64 ∧
  weight owns p.slots ≤ p.count ∧ p.count < 2^64

def move (xs : List Phase) (i : Nat) (src dest : Phase) : Option (List Phase) :=
  if xs[i]? = some src then some (xs.set i dest) else none

theorem change {xs : List Phase} {i a b ys} (ok : move xs i a b = some ys)
    (f : Phase → Nat) :
    weight f ys + f a = weight f xs + f b := by
  induction xs generalizing i ys with
  | nil => simp [move] at ok
  | cons x xs ih =>
    cases i with
    | zero => simp [move] at ok; obtain ⟨rfl,rfl⟩ := ok; simp [weight]; omega
    | succ i =>
      simp [move] at ok
      obtain ⟨test,rfl⟩ := ok
      have rest := ih (i:=i) (ys:=xs.set i b) (by simp [move,test])
      simp [weight]
      omega

theorem updated {xs : List Phase} {i a b ys} (ok : move xs i a b = some ys) :
    xs[i]? = some a ∧ ys[i]? = some b ∧ ys.length = xs.length ∧
    ∀ j, i ≠ j → ys[j]? = xs[j]? := by
  simp [move] at ok
  obtain ⟨test,rfl⟩ := ok
  have n : i < xs.length := by grind
  simp [List.getElem?_set,n]
  grind

theorem push (xs : List Phase) (y : Phase) (f : Phase → Nat) :
    weight f (xs ++ [y]) = weight f xs + f y := by
  induction xs <;> simp_all [weight,Nat.add_assoc]

def Pool.shift (p : Pool) (i : Nat) (a b : Phase) (n : Nat) : Option Pool := do
  let ys ← move p.slots i a b
  return ⟨ys,n⟩

def Pool.step (p : Pool) : Op → Option Pool
  | .add i n =>
    if i = p.slots.length ∧ n = p.count ∧ n + 1 < 2^64 then
      some ⟨p.slots ++ [if n < 64 then .reserved else .rejected],n + 1⟩
    else none
  | .compensate i => p.shift i .rejected .spent (p.count-1)
  | .failed i => p.shift i .reserved .spent (p.count-1)
  | .spawn i => p.shift i .reserved .live p.count
  | .release i => p.shift i .live .spent (p.count-1)

theorem owners (xs : List Phase) : weight owns xs ≤ weight counts xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih => cases p <;> simp only [weight,owns,counts] <;> omega

theorem balance {p q : Pool} {op} (safe : p.Safe) (ok : p.step op = some q) :
    q.Safe := by
  obtain ⟨eq,cap,le,small⟩ := safe
  cases op with
  | add i n =>
    simp [Pool.step] at ok
    obtain ⟨⟨rfl,rfl,room⟩,rfl⟩ := ok
    simp only [Pool.Safe,push]
    split <;> simp only [owns,counts] <;> omega
  | _ =>
    simp only [Pool.step,Pool.shift,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨ys,h,rfl⟩ := ok
    have total := change h counts
    have admitted := change h owns
    simp only [owns,counts] at total admitted
    simp only [Pool.Safe]
    have sub := owners ys
    omega

def replayPool : Pool → List Op → Option Pool
  | p,[] => some p
  | p,a::xs => (p.step a).bind fun q => replayPool q xs

theorem all_steps {ops p q} (good : Pool.Safe p)
    (ok : replayPool p ops = some q) : q.Safe := by
  induction ops generalizing p with
  | nil => cases ok; exact good
  | cons x xs ih =>
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (balance good first) rest

theorem reachable {ops q} (ok : replayPool {} ops = some q) : q.Safe :=
  all_steps (by unfold Pool.Safe; decide) ok

end HttpWatch
