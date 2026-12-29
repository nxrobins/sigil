import FileWrite.Gate
import FileWrite.Service

namespace FileWrite

inductive Entry where
  | mediate (m : Mediation)
  | refused (f : Fault) (traced : Bool)
  | truncate (o : Object)
  | io (e : Event)
  deriving DecidableEq, Repr

abbrev Journal := List Entry

def tail (ts : List Turn) : Decision → Journal
  | .early f => [.refused f false]
  | .reject f => [.refused f true]
  | .transfer o xs => .truncate o :: (serve o xs ts).events.map Entry.io

def history (r : Request) (w : World) (ts : List Turn) : Journal :=
  let g := mediate r w
  g.mediation.map Entry.mediate ++ tail ts g.result

def reply : Entry → Option Int
  | .refused f _ => some f.code
  | .io (.reply n) => some n
  | _ => none

/-- A report from the shim instrumentation is not the write ledger. -/
def instrument (bodySize : Nat) : Entry → Option (Int × Nat)
  | .refused f true => some (f.code,0)
  | .io (.reply n) => some (n, if n = 0 then bodySize else 0)
  | _ => none

abbrev Files := Object → Option Bytes

def replaceAt (files : Files) (o : Object) (xs : Bytes) : Files :=
  fun key => if key = o then some xs else files key

/-- Only payload effects. Metadata, instrumentation, buffers and the
    guest frame are separate. No implicit rollback on error or stop. -/
def record (files : Files) : Entry → Files
  | .truncate o => replaceAt files o []
  | .io (.commit o xs) => replaceAt files o ((files o).getD [] ++ xs)
  | _ => files

def observed (files : Files) (h : Journal) : Files := h.foldl record files

theorem observed_append (files a b) :
    observed files (a ++ b) = observed (observed files a) b := List.foldl_append

theorem unchanged (files) (ms : List Mediation) : observed files (ms.map Entry.mediate) = files := by
  induction ms with
  | nil => rfl
  | cons m ms ih => exact ih

theorem prefix_split {α} {a b c : List α} (p : a <+: b ++ c) :
    a <+: b ∨ ∃ d, a = b ++ d ∧ d <+: c := by
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append b c) with h | ⟨d,eq⟩
  · exact Or.inl h
  · subst a
    obtain ⟨e,h⟩ := p
    exact Or.inr ⟨d,rfl,e,List.append_cancel_left (by rw [← List.append_assoc,h])⟩

theorem map_cut {α β} {f : α → β} {a : List β} {b : List α} (p : a <+: b.map f) :
    ∃ d, a = d.map f ∧ d <+: b := by
  exact ⟨b.take a.length,by rw [List.map_take]; exact List.prefix_iff_eq_take.mp p,
    List.take_prefix ..⟩

theorem accumulate {o s t es} (r : run o s es = some t) (files xs) :
    observed (replaceAt files o xs) (es.map Entry.io) = replaceAt files o (xs ++ writes es) := by
  induction es generalizing s xs with
  | nil => simp [observed,writes]
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at r
    obtain ⟨u,took,rest⟩ := r
    change observed (record (replaceAt files o xs) (.io e)) (es.map Entry.io) = _
    cases e with
    | commit id ys =>
      have eq : id = o := by
        cases s <;> simp only [step] at took <;> try contradiction
        split at took
        · exact (by assumption : id = o ∧ ys ≠ [] ∧ _).1
        · contradiction
      subst id
      have adjust : record (replaceAt files o xs) (.io (.commit o ys)) =
          replaceAt files o (xs ++ ys) := by
        funext key
        by_cases key = o <;> simp_all [record,replaceAt]
      rw [adjust,ih rest,writes,List.append_assoc]
    | _ => exact ih rest xs

theorem post {o xs es t} (r : run o (next xs) es = some t) (files) (ms : List Mediation) :
    observed files (ms.map Entry.mediate ++ .truncate o :: es.map Entry.io) =
      replaceAt files o (writes es) := by
  rw [observed_append,unchanged]
  exact (accumulate r files [])

end FileWrite
