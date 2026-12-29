import SolverHost.Result

namespace SolverHost
open CNF (Formula Certificate wire accepts Satisfiable)

/-- Check a mathematical claim only with its own witness. A transcript alone
    establishes a conditional ABI result, never the truth of the submitted CNF. -/
def certify (p : Package) (c : Call) (n : Nat) (o : Observation) (f : Filter)
    (e : Evidence) (q : Formula) (cert : Certificate) : Option Int := do
  let z ← verify p c n o f e
  guard (!q.isEmpty && accepts q z cert)
  guard (e.actions.contains (.parse (wire q)))
  return z

variable {p : Package} {c : Call} {n : Nat} {o : Observation} {f : Filter}
  {e : Evidence} {z : Int} {q : Formula} {cert : Certificate}

theorem certified : certify p c n o f e q cert = some z ↔
    verify p c n o f e = some z ∧ q ≠ [] ∧ accepts q z cert = true ∧ Valid c (wire q) := by
  unfold certify
  cases h : verify p c n o f e with
  | none => simp
  | some value =>
    have bind := parse_iff (xs:=wire q) h
    by_cases same : value = z
    · subst z; simp [guard,failure,bind]; (repeat' split) <;> simp_all <;> grind
    · simp [guard,failure]; (repeat' split) <;> simp_all

theorem truth (ok : certify p c n o f e q cert = some z) :
    (z = 1 ∧ o = .sat ∧ Satisfiable q ∨ z = 0 ∧ o = .unsat ∧ ¬ Satisfiable q) ∧
    wire q = (c.input.memory.drop c.arg.ptr.toInt.toNat).take c.arg.len.toInt.toNat ∧
    c.grants ≠ 0 ∧ (wire q).length ≤ cap ∧
    invoke p.image c n o = some (⟨c.input,z⟩,e.remaining) := by
  obtain ⟨a,_,b,h⟩ := certified.mp ok
  have code := (backend_result a h).1
  obtain ⟨_,_,_,size,_,slice⟩ := snapshot h
  refine ⟨?_,slice,h.1,size,guest a⟩
  rcases CNF.sound b with ⟨eq,logic⟩|⟨eq,logic⟩
  · exact .inl ⟨eq,by cases o <;> simp_all [Observation.code],logic⟩
  · exact .inr ⟨eq,by cases o <;> simp_all [Observation.code],logic⟩

theorem agree {q' cert' z' e' o' f' n'}
    (left : certify p c n o f e q cert = some z)
    (right : certify p c n' o' f' e' q' cert' = some z') : q = q' ∧ z = z' := by
  have same := (truth left).2.1.trans (truth right).2.1.symm
  exact ⟨CNF.injective same,CNF.same_reply same (certified.mp left).2.2.1
    (certified.mp right).2.2.1⟩

theorem required (ready : Ready c n) (valid : Valid c (wire q)) (ne : q ≠ [])
    (pass : accepts q o.code cert = true) (filter : Filter) :
    certify canonical c n o filter (expected c n filter (.solve (wire q) o)) q cert = some o.code := by
  have checked := complete ready o filter
  rw [solves.mpr ⟨valid,rfl⟩] at checked
  exact certified.mpr ⟨checked,ne,pass,valid⟩

theorem refused (no : o = .unknown ∨ o = .empty ∨ c.grants = 0 ∨ n = 0) :
    certify p c n o f e q cert = none := by
  cases eq : certify p c n o f e q cert with
  | none => rfl
  | some value =>
    have ready := (verified.mp (certified.mp eq).1).2.1.2
    obtain ⟨claim,_,grant,_⟩ := truth eq
    grind

end SolverHost
