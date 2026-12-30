import SolverHost.Guest

namespace SolverHost

variable {p : Package} {c : Call} {n : Nat} {o : Observation} {f : Filter}
  {e : Evidence} {z : Int} {xs : Bytes}

theorem denied (ok : verify p c n o f e = some z) :
    z = -403 ↔ c.grants = 0 := by
  rw [(verified.mp ok).2.2.2,← permission (o:=o)]
  cases route c o with
  | solve bs v => cases v <;> simp [Route.code,Observation.code]
  | _ => simp [Route.code]

theorem denial (ok : verify p c n o f e = some z) (no : c.grants = 0) :
    z = -403 ∧ e.actions = [.request c.arg,.authority false,deny,.reply (-403)] := by
  have eq := (denied ok).mpr no
  exact ⟨eq,by rw [(checked ok).2.2.2.1,permission.mpr no,eq]; rfl⟩

theorem diagnostics (ok : verify p c n o f e = some z) :
    e.diagnostics = if f.compiled && f.enabled && (c.grants == 0) then [deny] else [] := by
  rw [(checked ok).2.2.1,(checked ok).2.2.2.1]
  simp only [Bool.and_eq_true,beq_iff_eq,← permission (c:=c) (o:=o)]
  cases route c o with
  | solve bs v => cases v <;> simp [project,before,localEvents,backend]
  | _ => simp [project,before,localEvents,deny]

theorem observed {c' n' o' e' z'} (a : verify p c n o f e = some z)
    (b : verify p c' n' o' f e' = some z') (on : f.compiled = true) (showing : f.enabled = true) :
    e.diagnostics = e'.diagnostics ↔ (c.grants = 0 ↔ c'.grants = 0) := by
  rw [diagnostics a,diagnostics b,on,showing]
  simp
  split <;> split <;> simp_all

theorem mediation (ok : verify p c n o f e = some z) (hit : Event.parse xs ∈ e.actions) :
    Valid c xs ∧ e.actions =
      [.request c.arg,.authority true,.length c.arg.len,.exports true,.attemptRead c.arg,
        .snapshot xs,.decode true,.interiorNul false] ++ backend xs o ++ [.reply z] := by
  rw [(checked ok).2.2.2.1] at hit ⊢
  cases eq : route c o with
  | solve bs v =>
    obtain ⟨h,rfl⟩ := solves.mp eq
    rw [eq] at hit
    have same : xs = bs := by
      cases v <;> simpa [before,localEvents,backend] using hit
    subst xs
    exact ⟨h,by simp [before,localEvents]⟩
  | _ => rw [eq] at hit; simp [before,localEvents,deny] at hit

theorem parse_iff (ok : verify p c n o f e = some z) :
    Event.parse xs ∈ e.actions ↔ Valid c xs := by
  refine ⟨fun h => (mediation ok h).1,fun h => ?_⟩
  rw [(checked ok).2.2.2.1,solves.mpr ⟨h,rfl⟩]
  simp [before,localEvents,backend]

theorem backend_result (ok : verify p c n o f e = some z) (h : Valid c xs) :
    z = o.code ∧ (∀ v, Event.check v ∈ e.actions ↔ v = o ∧ o ≠ .empty) := by
  rw [(checked ok).2.2.2.1,(verified.mp ok).2.2.2,solves.mpr ⟨h,rfl⟩]
  cases o <;> simp [before,localEvents,backend,Route.code]

theorem verdict (ok : verify p c n o f e = some z) :
    (z = 0 ∨ z = 1) ↔ (∃ xs, Valid c xs) ∧ (o = .unsat ∨ o = .sat) := by
  have h : (∃ xs, Valid c xs) ↔ ∃ xs, route c o = .solve xs o := by simp [solves]
  rw [h,(verified.mp ok).2.2.2]
  cases eq : route c o with
  | solve bs v =>
    cases (solves.mp eq).2
    cases o <;> simp [Route.code,Observation.code]
  | _ => simp [Route.code]

theorem negative (ok : verify p c n o f e = some z) (err : z ≠ 0 ∧ z ≠ 1) :
    (z = -403 ∨ z = -400 ∨ z = -413 ∨ z = -500 ∨ z = -408) ∧
    DirectoryHost.exposure ⟨c.input,z⟩ = .error (-z) := by
  suffices code : z = -403 ∨ z = -400 ∨ z = -413 ∨ z = -500 ∨ z = -408 from
    ⟨code,trapped _ (by omega)⟩
  rw [(verified.mp ok).2.2.2] at *
  cases eq : route c o with
  | solve bs v => rw [eq] at err; cases v <;> simp_all [Route.code,Observation.code]
  | _ => simp [Route.code]

end SolverHost
