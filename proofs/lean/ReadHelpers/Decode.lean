import ReadHelpers.Input

namespace ReadHelpers.Input
open CsvRead ReadRuntime

def route (low : List Nat) (ok : Bool) :=
  [(0,0),(1,0)] ++ atFn 2 low ++ [(1,1),(0,1),(0,2)] ++
  (if ok then [(0,4),(0,6)] else [(0,5)]) ++ [(0,7)]

def negative (n : Int) := route (if n < 0 then [0,2,15] else [0,1,2,15]) false
def capped := route [0,1,3,4,15] false
def scanned (ok : Bool) := route [0,1,3,5,6,7,8,10,12,13,14,15] ok

variable {m : Memory} {size limit : Nat} {p n : Int}

theorem before (hn : n < 0) :
    execute m size limit p n = some ⟨.error 400,negative n⟩ := by
  change drive graph (validate m size limit) 17 (2, if decide (n < 0) then 2 else 1)
    [(1,1),(0,1)] (.pair p n) [(2,0),(1,0),(0,0)] = _
  rw [if_pos (decide_eq_true hn),negative,if_pos hn]
  rfl

def afterLimit (m size limit p n) :=
  drive graph (validate m size limit) 15 (2, if decide (Int.toNat n > limit) then 4 else 5)
    [(1,1),(0,1)] (.sized p n.toNat) [(2,3),(2,1),(2,0),(1,0),(0,0)]

theorem nonnegative (hn : ¬ n < 0) :
    execute m size limit p n =
    if p < 0 then some ⟨.error 400,negative n⟩ else afterLimit m size limit p n := by
  change drive graph (validate m size limit) 17 (2,if decide (n < 0) then 2 else 1)
    [(1,1),(0,1)] (.pair p n) [(2,0),(1,0),(0,0)] = _
  rw [if_neg (by simp only [decide_eq_true_eq,hn,not_false_eq_true] : ¬ decide (n < 0) = true)]
  change drive graph (validate m size limit) 16 (2,if decide (p < 0) then 2 else 3)
    [(1,1),(0,1)] (.pair p n) [(2,1),(2,0),(1,0),(0,0)] = _
  simp only [decide_eq_true_eq,negative,if_neg hn]
  split <;> rfl

def readRange (m size limit p n) :=
  let v : Value := if p ≤ p+n ∧ p+n ≤ size then .window p (p+n-p) else .vector none
  drive graph (validate m size limit) 9 (2,13) [(1,1),(0,1)] v
    [(2,12),(2,10),(2,8),(2,7),(2,6),(2,5),(2,3),(2,1),(2,0),(1,0),(0,0)]

theorem endCheck (h : p.toNat+n.toNat < usizeBound) :
    afterLimit m size limit p n =
      if n.toNat > limit then some ⟨.error 413,capped⟩
      else readRange m size limit p.toNat n.toNat := by
  simp only [afterLimit,decide_eq_true_eq]
  split
  · rfl
  · change drive graph (validate m size limit) 14 (2,6) [(1,1),(0,1)]
      (.checked p.toNat n.toNat
        (if p.toNat+n.toNat < usizeBound then some (p.toNat+n.toNat) else none))
      [(2,5),(2,3),(2,1),(2,0),(1,0),(0,0)] = _
    rw [if_pos h]
    rfl

def vector (m size limit) (xs : Option Bytes) :=
  drive graph (validate m size limit) 8 (2,14) [(1,1),(0,1)] (.vector xs)
    [(2,13),(2,12),(2,10),(2,8),(2,7),(2,6),(2,5),(2,3),(2,1),(2,0),(1,0),(0,0)]

theorem load (m size limit p n) :
    readRange m size limit p n =
      vector m size limit (if p+n ≤ size then copyOut m p n else none) := by
  simp only [readRange,Nat.le_add_right,true_and,Nat.add_sub_cancel_left]
  split <;> rfl

def convert (xs : Bytes) := String.fromUTF8? (ByteArray.mk xs.toArray)
def answer : Option Bytes → Done Value
  | none => ⟨.error 400,scanned false⟩
  | some xs =>
    ⟨match convert xs with | some s => .text s | none => .error 400,scanned true⟩

theorem mapped (m size limit xs) : vector m size limit xs = some (answer xs) := by
  cases xs with
  | none => rfl
  | some xs =>
    change drive graph (validate m size limit) 2 (0,6) []
      (.decoded (convert xs))
      [(0,4),(0,2),(0,1),(1,1),(2,15),(2,14),(2,13),(2,12),(2,10),(2,8),
        (2,7),(2,6),(2,5),(2,3),(2,1),(2,0),(1,0),(0,0)] = _
    simp only [answer]
    cases convert xs <;> rfl

def normal (m : Memory) (size limit : Nat) (p n : Int) : Done Value :=
  if n < 0 ∨ p < 0 then ⟨.error 400,negative n⟩
  else if n.toNat > limit then ⟨.error 413,capped⟩
  else answer (if p.toNat + n.toNat ≤ size then copyOut m p.toNat n.toNat else none)

def Signed (x : Int) := -2147483648 ≤ x ∧ x < 2147483648

theorem complete (hp : Signed p) (hn : Signed n) :
    execute m size limit p n = some (normal m size limit p n) := by
  by_cases neg : n < 0
  · rw [before neg,normal,if_pos (Or.inl neg)]
  have noWrap : p.toNat+n.toNat < usizeBound := by unfold Signed usizeBound at *; omega
  rw [nonnegative neg,normal]
  by_cases low : p < 0
  · rw [if_pos low,if_pos (Or.inr low)]
  rw [if_neg low,if_neg (not_or_intro neg low),endCheck noWrap,load,mapped]
  split <;> rfl

theorem threshold (hp : Signed p) (hn : Signed n) (fuel : Nat) :
    execute m size limit p n fuel =
      if (normal m size limit p n).blocks.length ≤ fuel then some (normal m size limit p n)
      else none := exact_steps (complete hp hn) fuel

end ReadHelpers.Input
