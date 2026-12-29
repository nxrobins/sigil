import KvIdentity.Names
import KeyValue.Boundary

namespace KvIdentity
open KeyValue

abbrev Address := Nat × Octets

def site (s : Slot) (r : Role) : Address := (s.root,leaf s.name r)

theorem site_eq {s t : Slot} {r u : Role} :
    site s r = site t u ↔ s = t ∧ r = u := by
  cases s; cases t
  simp [site,distinct,and_assoc]

structure File where
  id : Nat
  bytes : Octets
  deriving DecidableEq, Repr

/-- An identity denotes one lifetime. The monotonically increasing
    supply is local to the modeled store, independent of OS numbering. -/
structure Disk where
  files : Address → Option File
  next : Nat

def payloadAt (d : Disk) (a : Address) := (d.files a).map File.bytes

def view (d : Disk) : Store :=
  fun s => ⟨payloadAt d (site s .value),payloadAt d (site s .temp)⟩

def assign (d : Disk) (a : Address) (x : Option File) : Disk :=
  {d with files := fun b => if b = a then x else d.files b}

def writing (d : Disk) (a : Address) (f : Octets → Octets) : Disk :=
  match d.files a with
  | none => assign {d with next := d.next+1} a (some ⟨d.next,f []⟩)
  | some old => assign d a (some ⟨old.id,f old.bytes⟩)

def publishAt (d : Disk) (s : Slot) :=
  assign (assign d (site s .temp) none) (site s .value) (d.files (site s .temp))

def changeAt (d : Disk) (s : Slot) : Act → Disk
  | .truncate => writing d (site s .temp) (fun _ => [])
  | .handle (.commit _ xs) => writing d (site s .temp) (· ++ xs)
  | .publish => publishAt d s
  | .cleaned => assign d (site s .temp) none
  | .deleted => assign d (site s .value) none
  | _ => d

def step (d : Disk) : Entry → Disk
  | .action s a => changeAt d s a
  | _ => d

def applyLog (d : Disk) (j : Journal) := j.foldl step d

theorem apply_append (d a b) :
    applyLog d (a ++ b) = applyLog (applyLog d a) b := List.foldl_append

theorem writing_at (d a f) : (writing d a f).files a =
    some ⟨((d.files a).map File.id).getD d.next,f ((payloadAt d a).getD [])⟩ := by
  cases h : d.files a <;> simp [writing,h,assign,payloadAt]

theorem writing_away {b a : Address} (ne : b ≠ a) (d f) :
    (writing d a f).files b = d.files b := by
  unfold writing
  split <;> simp [assign,ne]

theorem away {s b} (pub : b ≠ site s .value) (tmp : b ≠ site s .temp) (d a) :
    (changeAt d s a).files b = d.files b := by
  cases a with
  | handle e =>
    cases e <;> simp [changeAt,writing_away tmp]
  | _ => simp [changeAt,publishAt,assign,pub,tmp,writing_away tmp]

theorem cell_step (d s a) :
    view (changeAt d s a) s = update (view d s) a := by
  have ne : site s .value ≠ site s .temp := by simp [site_eq]
  cases a with
  | handle e =>
    cases e <;> simp [changeAt,update,view,payloadAt,writing_at,writing_away ne]
  | _ => simp [changeAt,update,view,payloadAt,publishAt,assign,ne,Ne.symm ne,
      writing_at,writing_away ne]

theorem view_step (d s a t) :
    view (changeAt d s a) t = if s = t then update (view d t) a else view d t := by
  by_cases eq : s = t
  · subst t; simp [cell_step]
  · have keep (r) := away (s:=s) (b:=site t r) (by simp [site_eq,Ne.symm eq])
          (by simp [site_eq,Ne.symm eq]) d a
    simp [view,payloadAt,eq,keep]

theorem physical (d : Disk) (j : Journal) :
    view (applyLog d j) = observe (view d) j := by
  funext t
  induction j generalizing d with
  | nil => rfl
  | cons x xs ih =>
    change view (applyLog (step d x) xs) t = _
    rw [ih]
    cases x with
    | action s a =>
      simp only [step,observe,view_step,atSlot,effects,List.filterMap_cons,applyCell]
      by_cases eq : s = t <;> simp [eq]
    | _ => rfl

end KvIdentity
