import ReadProvider.Roots

namespace ReadProvider
open CsvRead

/-- A key names one object lifetime, including its mount and generation.
    The model keeps a single fixed root key. Bindings are the component
    transitions observed after canonicalization. -/
abbrev Slot := Nat × Bytes
abbrev Tree := Slot → Option Nat

structure Edit where
  slot : Slot
  target : Option Nat
  deriving Repr, DecidableEq

def edit (t : Tree) (e : Edit) : Tree :=
  fun k => if k = e.slot then e.target else t k

def applyEdits (t : Tree) (es : List Edit) := es.foldl edit t

structure Trail where
  key : Nat
  used : List Slot
  deriving Repr, DecidableEq

def follow (t : Tree) : Nat → Path → Option Trail
  | key, [] => some ⟨key,[]⟩
  | key, name::tail => do
    let child ← t (key,name)
    let next ← follow t child tail
    some ⟨next.key,(key,name)::next.used⟩

def apart (trail : Trail) (es : List Edit) :=
  es.all (fun e => !trail.used.contains e.slot)

variable {k : Nat} {p : Path} {t u : Tree} {a b : Trail} {es : List Edit}

theorem congruent (hit : follow t k p = some a)
    (same : ∀ name ∈ a.used, u name = t name) : follow u k p = some a := by
  induction p generalizing k a with
  | nil => exact hit
  | cons name tail ih =>
    simp only [follow,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hit
    obtain ⟨child,down,next,found,rfl⟩ := hit
    have step := same (k,name) (by simp)
    have rest := ih found (fun x mem => same x (by simp [mem]))
    simp [follow,step,down,rest]

theorem untouched {name} (t : Tree) (safe : ∀ e ∈ es, name ≠ e.slot) :
    applyEdits t es name = t name := by
  induction es generalizing t with
  | nil => rfl
  | cons e more ih =>
    change applyEdits (edit t e) more name = t name
    rw [ih _ (fun i mem => safe _ (by simp [mem]))]
    exact if_neg (safe e (by simp))

theorem protected_prefix (hit : follow t k p = some a) (safe : apart a es = true)
    {before : List Edit} (cut : before <+: es) :
    follow (applyEdits t before) k p = some a := by
  apply congruent hit
  intro name mem
  apply untouched
  intro e changed eq
  have no := List.all_eq_true.mp safe e (cut.subset changed)
  simp [← eq,mem] at no

theorem extends_at {tail}
    (left : follow t k p = some a) (right : follow t a.key tail = some b) :
    follow t k (p ++ tail) = some ⟨b.key,a.used ++ b.used⟩ := by
  induction p generalizing k a with
  | nil =>
    simp [follow] at left
    subst a
    exact right
  | cons x xs ih =>
    simp only [follow,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at left
    obtain ⟨child,down,next,found,rfl⟩ := left
    have rest := ih found right
    simp [follow,down,rest]

theorem ancestor {base} (hit : follow t k p = some a) (under : base <+: p) :
    ∃ parent, follow t k base = some parent ∧ parent.used <+: a.used ∧
      ∀ edits, edits <+: es → apart a es = true → follow (applyEdits t edits) k base = some parent := by
  suffices sub : ∃ parent, follow t k base = some parent ∧ parent.used <+: a.used by
    obtain ⟨parent,h,before⟩ := sub
    refine ⟨parent,h,before,fun edits cut safe => protected_prefix h ?_ cut⟩
    apply List.all_eq_true.mpr
    intro e mem
    have no := List.all_eq_true.mp safe e mem
    simp at no ⊢
    exact fun mem => no (before.subset mem)
  obtain ⟨rest,rfl⟩ := under
  induction base generalizing k a with
  | nil => exact ⟨⟨k,[]⟩,rfl,List.nil_prefix⟩
  | cons x xs ih =>
    simp only [List.cons_append,follow,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq] at hit
    obtain ⟨child,down,next,found,rfl⟩ := hit
    obtain ⟨parent,there,sub⟩ := ih found
    exact ⟨⟨parent.key,(k,x)::parent.used⟩,by simp [follow,down,there],
      (List.prefix_cons_inj _).mpr sub⟩

end ReadProvider
