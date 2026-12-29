import RuntimeImports.Existence
import RuntimeImports.Enumeration

set_option maxRecDepth 16384
namespace RuntimeImports.Combined
open SolverHost SolverHost.CNF Independent

def observation (q : Formula) : Observation := if truthTable q then .sat else .unsat

theorem decision {g q tail n o} (grant : g ≠ 0) (bound : g ≤ 256)
    (size : (wire q).length ≤ cap) (paid : 0 < n) (ne : q ≠ []) (f : Filter) :
    let c := fresh g (wire q) tail
    (∃ cert e z, certify canonical c n o f e q cert = some z) ↔ o = observation q := by
  dsimp only
  constructor
  · rintro ⟨cert,e,z,ok⟩
    exact toObservation ok
  intro matchObs
  have ok : o = .sat ∧ Satisfiable q ∨ o = .unsat ∧ ¬ Satisfiable q := by
    rw [matchObs,observation,← tableSat]
    cases truthTable q <;> simp
  obtain ⟨cert,accepted⟩ := (WitnessCheck.fresh_iff (tail:=tail) grant bound size paid ne f).mpr ok
  exact ⟨cert,_,_,accepted⟩

theorem exposed {g q tail n} (grant : g ≠ 0) (bound : g ≤ 256)
    (size : (wire q).length ≤ cap) (paid : 0 < n) (ne : q ≠ []) (f : Filter) :
    let c := fresh g (wire q) tail
    let o := observation q
    ∃ cert e z, certify canonical c n o f e q cert = some z ∧
      e.diagnostics = [] ∧ e.remaining + 1 = n ∧
      invoke template c n o = some (⟨c.input,z⟩,e.remaining) ∧
      DirectoryHost.exposure ⟨c.input,z⟩ = .ok (if truthTable q then [0] else []) := by
  obtain ⟨cert,e,z,ok⟩ := (decision (o:=observation q) (tail:=tail) grant bound size paid ne f).mpr rfl
  obtain ⟨quiet,left,_⟩ := authorized ok
  exact ⟨cert,e,z,ok,quiet,left,guest (certified.mp ok).1,packed ok⟩

end RuntimeImports.Combined
