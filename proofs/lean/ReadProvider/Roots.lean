import ReadStartup.Security

namespace ReadProvider
open CsvRead

/-- A canonical Unix path is represented without the common root marker.
    A component may contain arbitrary nonzero bytes other than slash. -/
def clean (b : Bytes) :=
  !b.isEmpty && b != [46] && b != [46,46] && !b.contains 0 && !b.contains 47

def normal (p : Path) := p.all clean

def absolute (p : Path) : Bytes := 47 :: [47].intercalate p

def parse (wire : Bytes) : Option Path := do
  let 47 :: body := wire | none
  let p := if body.isEmpty then [] else List.splitOn 47 body
  if normal p && absolute p == wire then some p else none

theorem render {p} (ok : normal p = true) : parse (absolute p) = some p := by
  cases p with
  | nil => rfl
  | cons a t =>
    have distinct : ∀ b ∈ a::t, (47 : UInt8) ∉ b := by
      intro b mem
      have h := List.all_eq_true.mp ok b mem
      simp [clean] at h
      exact h.2
    have nonempty : a ≠ [] := by
      have h := List.all_eq_true.mp ok a (by simp)
      intro e
      subst a
      contradiction
    have ne : ([47] : Bytes).intercalate (a::t) ≠ [] := by
      cases t <;> simp [List.intercalate,nonempty]
    simp [parse,absolute,ne,List.splitOn_intercalate 47 distinct (by simp),ok]

theorem decoded {wire p} :
    parse wire = some p ↔ normal p = true ∧ wire = absolute p := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · dsimp only at h
      rename_i body
      generalize (if body.isEmpty then [] else List.splitOn 47 body) = q at h
      split at h
      next test =>
        cases h
        obtain ⟨ok,e⟩ := Bool.and_eq_true _ _ |>.mp test
        exact ⟨ok,(eq_of_beq e).symm⟩
      next => contradiction
    · cases h
  · rintro ⟨ok,rfl⟩
    exact render ok

theorem injective {x y} (a : normal x = true) (b : normal y = true)
    (same : absolute x = absolute y) : x = y := by
  have h := render a
  rw [same,render b] at h
  exact (Option.some.inj h).symm

/-- The outer iterator stops at the first successful whole-component
    comparison. The selected root is private evidence. -/
def matchesRoot : Path → Path → Bool
  | [],_ => true
  | _::_,[] => false
  | a::as,b::bs => a == b && matchesRoot as bs

def first (p : Path) : List Path → Option Path
  | [] => none
  | root::roots => if matchesRoot root p then some root else first p roots

theorem matches_iff (root p) : matchesRoot root p = true ↔ root <+: p := by
  induction root generalizing p with
  | nil => simp [matchesRoot]
  | cons a t ih =>
    cases p <;> simp [matchesRoot,List.cons_prefix_cons,ih]

theorem grants (r : Request) (p) : (first p r.roots).isSome = r.allows p := by
  unfold Request.allows
  induction r.roots with
  | nil => rfl
  | cons a t ih =>
    by_cases hit : a <+: p <;> simp [first,matches_iff,hit,ih]

theorem chosen {p roots base} (hit : first p roots = some base) :
    base <+: p ∧ ∃ before after, roots = before ++ base :: after ∧
      ∀ earlier ∈ before, ¬ earlier <+: p := by
  induction roots with
  | nil => cases hit
  | cons a t ih =>
    rw [first] at hit
    split at hit
    next yes =>
      cases hit
      exact ⟨(matches_iff ..).mp yes,[],t,rfl,by simp⟩
    next no =>
      obtain ⟨prefixOK,b,c,eq,skip⟩ := ih hit
      refine ⟨prefixOK,a::b,c,by rw [eq]; rfl,?_⟩
      simpa [show ¬ a <+: p from mt (matches_iff ..).mpr no]

end ReadProvider
