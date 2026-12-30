import ReadHelpers.Argument
import FileWrite.Decode

namespace WriteShim
open FileWrite
open ReadHelpers
open ReadHelpers.Input (graph validate usizeBound Signed Value)

/-- The writer takes a binary body. Enter Guest::bytes directly,
    without the string conversion of the path helper. -/
def bytesAt (m : CsvRead.Memory) (size limit : Nat) (p n : Int) :=
  drive graph (validate m size limit) 14 (1,0) [] (.pair p n) []

def readBack : Value → Option (Except Fault Bytes)
  | .error 400 => some (.error .bounds)
  | .error 413 => some (.error .tooLarge)
  | .bytes xs => some (.ok xs)
  | _ => none

def loaded (m size limit p n) :=
  (bytesAt m size limit p n).bind fun o => readBack o.state

def fetch (m : List UInt8) : CsvRead.Memory := fun i => m[i]?

theorem copied (m : Bytes) (p n : Nat) (ok : p+n ≤ m.length) :
    CsvRead.copyOut (fetch m) p n = some ((m.drop p).take n) := by
  refine CsvRead.copy_prefix ?_ _ (by rw [List.length_drop]; omega)
  intro j v h
  exact (List.getElem?_drop ..).symm.trans h

theorem signed (p : Int32) : Signed p.toInt := by
  exact ⟨p.le_toInt,p.toInt_lt⟩

def bytes (m : Bytes) (limit : Nat) (s : Slice) :=
  loaded (fetch m) m.length limit s.ptr.toInt s.len.toInt

theorem bytes_eq (m limit s) : bytes m limit s = some (copy m limit s) := by
  let p := s.ptr.toInt
  let n := s.len.toInt
  let v := validate (fetch m) m.length limit
  unfold bytes loaded copy window
  change (drive graph v 13 (2,0) [(1,1)] (.pair p n) [(1,0)]).bind _ = _
  change (drive graph v 12 (2,if decide (n < 0) then 2 else 1) [(1,1)] (.pair p n)
    [(2,0),(1,0)]).bind _ = _
  by_cases neg : n < 0
  · rw [if_pos (Or.inl neg),if_pos (decide_eq_true neg)]; rfl
  rw [if_neg (mt of_decide_eq_true neg)]
  change (drive graph v 11 (2,if decide (p < 0) then 2 else 3) [(1,1)] (.pair p n)
    [(2,1),(2,0),(1,0)]).bind _ = _
  by_cases low : p < 0
  · rw [if_pos (Or.inr low),if_pos (decide_eq_true low)]; rfl
  rw [if_neg (not_or_intro neg low),if_neg (mt of_decide_eq_true low)]
  change (drive graph v 10 (2,if decide (n.toNat > limit) then 4 else 5) [(1,1)]
    (.sized p n.toNat) [(2,3),(2,1),(2,0),(1,0)]).bind _ = _
  by_cases big : n.toNat > limit
  · rw [if_pos big,if_pos (decide_eq_true big)]; rfl
  rw [if_neg big,if_neg (mt of_decide_eq_true big)]
  change (drive graph v 9 (2,6) [(1,1)] (.checked p.toNat n.toNat
    (if p.toNat + n.toNat < usizeBound then some (p.toNat+n.toNat) else none))
    [(2,5),(2,3),(2,1),(2,0),(1,0)]).bind _ = _
  have hp : Signed p := signed _
  have hn : Signed n := signed _
  have fits : p.toNat+n.toNat < usizeBound := by unfold Signed usizeBound at *; omega
  rw [if_pos fits]
  change (drive graph v 4 (2,13) [(1,1)]
    (if p.toNat ≤ p.toNat+n.toNat ∧ p.toNat+n.toNat ≤ m.length then
       .window p.toNat (p.toNat+n.toNat-p.toNat) else .vector none)
    [(2,12),(2,10),(2,8),(2,7),(2,6),(2,5),(2,3),(2,1),(2,0),(1,0)]).bind _ = _
  rw [Nat.add_sub_cancel_left]
  by_cases ok : p.toNat+n.toNat ≤ m.length
  · rw [if_pos ⟨Nat.le_add_right _ _,ok⟩,if_neg (Nat.not_lt.mpr ok)]
    change (drive graph v 3 (2,14) [(1,1)]
      (.vector (CsvRead.copyOut (fetch m) p.toNat n.toNat))
      [(2,13),(2,12),(2,10),(2,8),(2,7),(2,6),(2,5),(2,3),(2,1),(2,0),(1,0)]).bind _ = _
    rw [copied _ _ _ ok]; rfl
  · rw [if_neg (fun t => ok t.2),if_pos (Nat.lt_of_not_ge ok)]; rfl

def text : Except Fault Bytes → Except Fault String
  | .error f => .error f
  | .ok xs => match String.fromUTF8? (ByteArray.mk xs.toArray) with
    | none => .error .utf8
    | some name => .ok name

def plain : Except Fault String → Except CsvRead.Issue String
  | .error .tooLarge => .error .longPath
  | .error _ => .error .malformed
  | .ok s => .ok s

/-- Guest::string merges two 400 errors. Preserve their provenance
    internally but check the exact return of the string helper too. -/
theorem same_string (m : Bytes) (s : Slice) :
    ReadHelpers.Input.argument (fetch m) m.length s.ptr.toInt s.len.toInt =
      some (plain (text (copy m pathCap s))) := by
  rw [ReadHelpers.Input.refines (signed _) (signed _)]
  simp only [ReadRuntime.slice,copy,window,Bool.or_eq_true,decide_eq_true_eq,CsvRead.pathLimit,pathCap]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  next room =>
    rw [copied _ _ _ (Nat.le_of_not_gt room)]
    simp only [text]
    cases String.fromUTF8? (ByteArray.mk (((m.drop s.ptr.toInt.toNat).take s.len.toInt.toNat).toArray)) <;> rfl

def outcome : Except CsvRead.Issue String → CsvRead.Issue ⊕ String
  | .ok s => .inr s
  | .error f => .inl f

def checkedString (m : Bytes) (s : Slice) : Option (Except Fault String) := do
  let result := text (← bytes m pathCap s)
  let original ← Input.argument (fetch m) m.length s.ptr.toInt s.len.toInt
  if outcome original = outcome (plain result) then some result else none

theorem string_eq (m s) : checkedString m s = some (text (copy m pathCap s)) := by
  simp [checkedString,bytes_eq,same_string]

end WriteShim
