import SolverHost.Witness

namespace RuntimeImports.Independent
open SolverHost.CNF

def candidateSets : List Atom → List (List Atom)
  | [] => [[]]
  | a :: xs => let rest := candidateSets xs; rest ++ rest.map (a :: ·)

theorem included (vars : List Atom) (e : Env) :
    vars.filter e ∈ candidateSets vars := by
  induction vars with
  | nil => simp [candidateSets]
  | cons v vs ih =>
    cases hv : e v with
    | false => exact (by simpa [candidateSets,hv] using
        (List.mem_append_left ((candidateSets vs).map (v :: ·)) ih))
    | true =>
      rw [candidateSets,List.filter_cons_of_pos hv]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def truthTable (q : Formula) :=
  (candidateSets (variables q)).any fun t => test (assign t) q

theorem tableSat {q : Formula} : truthTable q = true ↔ Satisfiable q := by
  constructor
  · intro ht
    obtain ⟨t,_,ok⟩ := List.any_eq_true.mp ht
    exact ⟨assign t,tested.mp ok⟩
  · rintro ⟨e,h⟩
    refine List.any_eq_true.mpr ⟨_,included _ e,tested.mpr ?_⟩
    intro c hc
    obtain ⟨l,m,yes⟩ := h c hc
    have used := declared hc m
    refine ⟨l,m,?_⟩
    simp [assign,List.mem_filter,used,yes]

theorem honestCode {q : Formula} {code : Int} {cert : Certificate}
    (ok : accepts q code cert = true) :
    code = (if truthTable q then 1 else 0) := by
  cases cert with
  | model trues =>
    simp [accepts] at ok
    rw [if_pos (tableSat.mpr ⟨_,tested.mp ok.2⟩)]
    exact ok.1
  | contradiction proof =>
    simp [accepts] at ok
    rw [if_neg (fun h => refuted ok.2 (tableSat.mp h))]
    exact ok.1

theorem unchangedQuery {q r : Formula} {code cert}
    (eq : wire q = wire r) (ok : accepts q code cert = true) :
    accepts r code cert = true ∧ code = (if truthTable r then 1 else 0) := by
  cases injective eq
  exact ⟨ok,honestCode ok⟩

theorem extension {q r steps} (stepOK : derive q steps = some r) :
    ∃ newer, newer.length = steps.length ∧ r = newer ++ q := by
  induction steps generalizing q with
  | nil =>
    simp only [derive,Option.some.injEq] at stepOK
    exact ⟨[],rfl,stepOK.symm⟩
  | cons s ss ih =>
    rw [derive] at stepOK
    split at stepOK
    · contradiction
    next c ok =>
      obtain ⟨extra,count,eq⟩ := ih stepOK
      exact ⟨extra ++ [c],by simp [count],by simp [eq]⟩

theorem equivalent {q r steps} (stepOK : derive q steps = some r) (e : Env) :
    Models e r ↔ Models e q := by
  constructor
  · intro h c included
    obtain ⟨extra,_,eq⟩ := extension stepOK
    exact h c (eq.symm ▸ List.mem_append_right extra included)
  · intro h
    induction steps generalizing q with
    | nil => simp [derive] at stepOK; exact stepOK ▸ h
    | cons s ss ih =>
      rw [derive] at stepOK
      split at stepOK
      · contradiction
      next c ok => exact ih stepOK (derived h ok)

theorem sameCode {q r steps} (stepOK : derive q steps = some r) :
    truthTable q = truthTable r := by
  apply Bool.eq_iff_iff.mpr
  simp only [tableSat,Satisfiable]
  exact exists_congr fun e => (equivalent stepOK e).symm

open SolverHost
variable {p : Package} {c : Call} {n : Nat} {o : Observation} {f : Filter}
  {e : Evidence} {z : Int} {q : Formula} {cert : Certificate}

theorem toObservation (ok : certify p c n o f e q cert = some z) :
    o = (if truthTable q then .sat else .unsat) := by
  obtain ⟨a,_,b,h⟩ := certified.mp ok
  have eq := (backend_result a h).1.symm.trans (honestCode b)
  cases o <;> cases x : truthTable q <;> simp_all [Observation.code]

theorem authorized (ok : certify p c n o f e q cert = some z) :
    e.diagnostics = [] ∧ e.remaining+1 = n ∧ 0 < c.grants ∧ c.grants ≤ 256 ∧
    e.actions = [.request c.arg,.authority true,.length c.arg.len,.exports true,
      .attemptRead c.arg,.snapshot (wire q),.decode true,.interiorNul false] ++
      backend (wire q) o ++ [.reply z] := by
  obtain ⟨a,_,_,h⟩ := certified.mp ok
  have grant := h.1
  refine ⟨?_,(checked a).2.2.2.2.1,Nat.pos_of_ne_zero grant,(verified.mp a).2.1.1,?_⟩
  · simp [diagnostics a,grant]
  · exact (mediation a ((parse_iff a).mpr h)).2

theorem packed {g xs t} (ok : certify p (fresh g xs t) n o f e q cert = some z) :
    DirectoryHost.exposure ⟨(fresh g xs t).input,z⟩ =
      .ok (if truthTable q then [0] else []) := by
  rw [honestCode (certified.mp ok).2.2.1]
  cases h : truthTable q
  · exact bytes_zero _
  · exact fresh_byte ..

end RuntimeImports.Independent
