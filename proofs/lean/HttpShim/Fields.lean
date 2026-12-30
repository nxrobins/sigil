import HttpBody.Witness

namespace HttpShim
open HttpHost

/-- Private scratch space. On a malformed line Rust drops the fields
    already pushed. Keep their count for the control path. -/
structure Rows where
  pushed : Fields
  complete : Bool
  deriving DecidableEq, Repr

def Rows.decision (r : Rows) : Decision Fields :=
  if r.complete then .pass r.pushed else .deny (-400)

def column (s : String) : Option (String × String) :=
  match s.splitOn ":" with
  | name :: v :: vs => some (trim name,trim (String.intercalate ":" (v::vs)))
  | _ => none

def rows : List String → Rows
  | [] => ⟨[],true⟩
  | line :: more =>
    let t := trim line
    if t = "" then rows more else
    match column t with
    | none => ⟨[],false⟩
    | some x =>
      let r := rows more
      ⟨x :: r.pushed,r.complete⟩

theorem rows_match (ls) : (rows ls).decision = parseFields ls := by
  induction ls with
  | nil => rfl
  | cons line more ih =>
    rw [rows,parseFields,← ih]
    simp only [column]
    split
    · exact rfl
    · cases (trim line).splitOn ":" with
      | nil => rfl
      | cons n vs =>
        cases vs with
        | nil => rfl
        | cons v rest => cases h : (rows more).complete <;> simp [Rows.decision,h]

def lines (ls : List String) := (ls.map trim).filter (· != "")

theorem pushes (ls) :
    ∃ suffix, (lines ls).map column = (rows ls).pushed.map some ++ suffix ∧
      (if (rows ls).complete then suffix = [] else suffix.head? = some none) := by
  induction ls with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons l ls ih =>
    obtain ⟨rest,eq,h⟩ := ih
    by_cases empty : trim l = ""
    · simpa [lines,rows,empty] using (show ∃ s, (lines ls).map column =
        (rows ls).pushed.map some ++ s ∧
        (if (rows ls).complete then s = [] else s.head? = some none) from ⟨_,eq,h⟩)
    · have step : lines (l::ls) = trim l :: lines ls := by simp [lines,empty]
      rw [step, List.map_cons,rows]
      cases v : column (trim l) with
      | none => exact ⟨none :: (lines ls).map column,by simp [empty]⟩
      | some x => exact ⟨rest,by simp [empty,eq,h]⟩

theorem first_bad {ls} (h : (rows ls).complete = false) :
    ((lines ls).map column)[(rows ls).pushed.length]? = some none := by
  obtain ⟨xs,eq,head⟩ := pushes ls
  simp only [h,Bool.false_eq_true,if_false] at head
  rw [eq,List.getElem?_append_right (by simp)]
  cases xs with
  | nil => contradiction
  | cons _ _ => simpa using head

end HttpShim
