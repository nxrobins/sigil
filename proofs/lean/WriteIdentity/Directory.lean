import ReadProvider.Tree
import FileWrite.Contract

namespace WriteIdentity
open ReadProvider
open FileWrite (Bytes Path Object Files)

/-- A bounded description of a directory tree, with one fixed root.
    A key denotes one object lifetime. An unused key may have a reserved
    path. The supplied path index is checked against all recorded edges. -/
abbrev Names := Nat → Option Path
abbrev Store := Nat → Option Bytes

structure System where
  root : Nat
  names : Names
  entries : List Edit
  changes : List Edit
  files : Store

def System.tree (f : System) := applyEdits (fun _ => none) f.entries
def System.atCut (f : System) (cut : List Edit) := applyEdits f.tree cut

def agrees (names : Names) (e : Edit) : Bool :=
  match e.target with
  | none => true
  | some k => match names e.slot.1 with
    | none => false
    | some p => decide (names k = some (p ++ [e.slot.2]))

def indexed (f : System) :=
  decide (f.names f.root = some []) && (f.entries ++ f.changes).all (agrees f.names)

def Consistent (names : Names) (t : Tree) : Prop :=
  ∀ s k, t s = some k → ∃ p, names s.1 = some p ∧ names k = some (p ++ [s.2])

variable {n : Names} {t : Tree} {f : System} {es : List Edit}

theorem preserve (h : Consistent n t) {e : Edit} (ok : agrees n e = true) :
    Consistent n (edit t e) := by
  intro s k hit
  by_cases eq : s = e.slot
  · subst s
    simp [edit] at hit
    simp only [agrees,hit] at ok
    split at ok
    · contradiction
    · exact ⟨_,by assumption,of_decide_eq_true ok⟩
  · exact h s k (by simpa [edit,eq] using hit)

theorem maintain (h : Consistent n t) (valid : ∀ e ∈ es, agrees n e = true) :
    Consistent n (applyEdits t es) := by
  induction es generalizing t with
  | nil => exact h
  | cons x xs ih =>
    exact ih (preserve h (valid x (by simp))) fun e mem => valid e (by simp [mem])

theorem prior (ok : indexed f = true) (sub : es <+: f.changes) :
    Consistent f.names (f.atCut es) := by
  obtain ⟨_,all⟩ := (Bool.and_eq_true ..).mp ok
  have each := List.all_eq_true.mp all
  have init : Consistent f.names (fun _ => none) := by intro s k h; cases h
  exact maintain (maintain init (fun e mem => each e (by simp [mem])))
    (fun e mem => each e (by simp [sub.subset mem]))

theorem route (ok : Consistent n t) {k path trail pre}
    (base : n k = some pre) (found : follow t k path = some trail) :
    n trail.key = some (pre ++ path) := by
  induction path generalizing k trail pre with
  | nil =>
    simp [follow] at found
    subst trail
    simpa using base
  | cons x xs ih =>
    simp only [follow,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at found
    obtain ⟨child,hit,next,rest,rfl⟩ := found
    obtain ⟨p,eq,label⟩ := ok (k,x) child hit
    cases Option.some.inj (eq.symm.trans base)
    simpa using ih label rest

theorem named (ok : indexed f = true) (valid : Consistent f.names t)
    {p a} (found : follow t f.root p = some a) : f.names a.key = some p := by
  have root := of_decide_eq_true ((Bool.and_eq_true ..).mp ok).1
  simpa using route valid root found

/-- No represented path alias of the selected object, even if the
    observations are from different prefixes of namespace activity. -/
theorem unique_path (ok : indexed f = true) (one : Consistent f.names t)
    {u} (two : Consistent f.names u) {p q a b}
    (left : follow t f.root p = some a) (right : follow u f.root q = some b)
    (same : a.key = b.key) : p = q := by
  have first := named ok one left
  rw [same,named ok two right] at first
  exact (Option.some.inj first).symm

def project (names : Names) (s : Store) : Files :=
  fun o => if names o.key = some o.path then s o.key else none

def put (s : Store) (k : Nat) (xs : Bytes) : Store :=
  fun j => if j = k then some xs else s j

theorem replaced {o : Object} (label : n o.key = some o.path) (s xs) :
    project n (put s o.key xs) = FileWrite.replaceAt (project n s) o xs := by
  funext other
  by_cases eq : other = o
  · subst other; simp [project,put,label,FileWrite.replaceAt]
  · by_cases same : other.key = o.key
    · have diff : o.path ≠ other.path := by
        intro h
        cases o; cases other; apply eq; congr; exact h.symm
      simp [project,FileWrite.replaceAt,eq,same,label,diff]
    · simp [project,put,FileWrite.replaceAt,eq,same]

end WriteIdentity
