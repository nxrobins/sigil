import CsvRead.Scan

namespace CsvRead

def install (m : Memory) (p : Nat) (xs : Bytes) : Memory := fun a =>
  if p ≤ a ∧ a < p + xs.length then xs[a-p]? else m a

theorem unchanged (m p xs a) (out : a < p ∨ p + List.length xs ≤ a) :
    install m p xs a = m a := by
  unfold install
  split <;> first | rfl | omega

theorem initialized (m p xs) : Holds (install m p xs) p xs := by
  intro j x h
  have lt := List.getElem?_eq_some_iff.mp h |>.choose
  simpa [install,lt] using h

theorem path_preserved (r : Request) (m xs) (placed : Holds m 1024 r.input) :
    Holds (install m r.bump xs) 1024 r.input := by
  intro i v h
  have lt := List.getElem?_eq_some_iff.mp h |>.choose
  rw [unchanged _ _ _ _ (Or.inl (by unfold Request.bump; omega))]
  exact placed i _ h

theorem log_item (xs : Bytes) (p j : Nat) :
    (remember p xs)[j]? = xs[j]?.map (fun x => (p+j,x)) := by
  induction xs generalizing p j with
  | nil => simp [remember]
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp [remember,ih,show p+1+j = p+(j+1) by omega]

theorem paid_read (d p b xs j a x) (observed :
    (expected d p b xs).reads.reverse[j]? = some (a,x)) :
    j < b ∧ j < List.length xs ∧ a = p+j ∧ xs[j]? = some x ∧
      j < (expected d p b xs).spent := by
  simp only [expected,List.reverse_reverse,log_item,List.getElem?_take] at observed
  split at observed
  next ok =>
    cases h : xs[j]? with
    | none => simp [h] at observed
    | some v =>
      simp [h] at observed
      have lt := List.getElem?_eq_some_iff.mp h |>.choose
      simp [expected,ok,lt,observed.1,observed.2]
      omega
  next => contradiction

inductive Outcome where
  | hostError (code : Nat)
  | fuel
  | ok (bytes : Bytes)
  deriving DecidableEq, Repr

def copyOut (m : Memory) : Nat → Nat → Option Bytes
  | _,0 => some []
  | p,n+1 => do
    let x ← m p
    return x :: (← copyOut m (p+1) n)

theorem copy_prefix {xs m p} (holds : Holds m p xs) (k) (size : k ≤ List.length xs) :
    copyOut m p k = some (xs.take k) := by
  induction k generalizing p xs with
  | zero => simp [copyOut]
  | succ k ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      have h : m p = some x := holds 0 x rfl
      have rest : Holds m (p+1) xs := by
        intro i y h'
        rw [show p+1+i = p+(i+1) by omega]
        exact holds (i+1) y (by simpa using h')
      simp [copyOut,h,ih rest (by simpa using size)]

def extract (m : Memory) : Stop → Option Outcome
  | .exhausted => some .fuel
  | .result v => do
    if v < 0 then return .hostError (-v).toNat
    let p := v.toNat / word
    let n := v.toNat % word
    if n = 0 then return .ok []
    guard (n ≤ fileLimit ∧ p+n ≤ memoryLimit)
    return .ok (← copyOut m p n)

theorem readback {xs m p} (holds : Holds m p xs)
    (room : p + xs.length ≤ memoryLimit) (size : xs.length ≤ fileLimit)
    {out} (portion : out <+: xs) :
    extract m (.result (packed p out.length)) = some (.ok out) := by
  have le := portion.length_le
  have len := List.prefix_iff_eq_take.mp portion
  have ptr : (packed p out.length).toNat / word = p := by
    simp only [packed,fileLimit,word] at *
    omega
  have width : (packed p out.length).toNat % word = out.length := by
    rw [Nat.mod_eq_sub_div_mul,ptr]
    simp only [packed,word]
    omega
  have space : p + out.length ≤ memoryLimit := by omega
  have lim := Nat.le_trans le size
  have pos : ¬ packed p out.length < 0 := Int.not_lt.mpr (range (p:=p) (by omega) lim).1
  simp only [extract,pos,if_false,ptr,width]
  split
  · have : out = [] := List.length_eq_zero_iff.mp (by assumption)
    rw [this]; rfl
  · simp [guard,lim,space,copy_prefix holds _ le,← len]

end CsvRead
