import ResultWasm.Words
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A slot starts after every older byte, including the immutable input.
def Located (base : Nat) (a : Arena) := a.ptr = base + a.prior.length

def Places (a : Arena) : Option Proposal → Prop
  | none => True
  | some p => ∀ base, Located base a → Allowed p.conditions → Located base p.dest.arena

theorem allocate_position (o v i k rest a) : Places a (invoke o v i k rest a) := by
  unfold invoke
  split
  · exact fun _ h _ => h
  · rename_i n _
    split
    all_goals simp only [Option.bind_eq_bind,Option.bind,move,Places,State.arena]
    all_goals first
      | trivial
      | intro base h ok
        have full : a.sealed := ok _ (by simp)
        simp [Located,Arena.data,Arena.bump,show a.ptr = _ from h,show a.slot.data.length = _ from full,Nat.add_assoc]
  · rename_i j _ _ _ _
    cases resolve o j with
    | none => simp [Places]
    | some r =>
      simp only [Option.bind_eq_bind,Option.bind]
      unfold guard
      split <;> first | exact fun _ h _ => h | trivial

theorem atom_position (o v xs i k rest a) : Places a (performAtom o v xs i k rest a) := by
  unfold performAtom
  dsimp only
  split
  all_goals first
    | exact allocate_position ..
    | exact fun _ h _ => h
    | exact True.intro
    | skip
  all_goals try simp only [Option.bind_eq_bind,Option.bind]
  all_goals split <;> first | exact fun _ h _ => h | trivial

theorem Step.position {o v xs s e t} (step : Step o v xs s e t) {base}
    (h : Located base s.arena) : Located base t.arena := by
  have place : Places s.arena (propose o v xs s) := by
    cases s with
    | initialized | returned => trivial
    | live f rest a =>
      rcases f with ⟨pc,l,r,vs⟩
      cases pc with
      | step => exact atom_position ..
      | block => exact fun _ g _ => g
      | done => cases l <;> first | exact fun _ g _ => g | trivial
      | branch | whenTrue =>
        simp only [State.arena,propose,choose]
        split <;> first | exact fun _ g _ => g | trivial
  cases step with
  | intro eq ok =>
    rw [eq] at place
    exact place base h ok

theorem Path.position {o v xs s q t} (p : Path o v xs s q t) {base} (h : Located base s.arena) :
    Located base t.arena := by
  induction p with
  | nil => exact h
  | cons step _ ih => exact ih (step.position h)

theorem initialized_bytes {a base} (h : Located base a) :
    base + a.data.length ≤ a.bump ∧ (a.sealed → base + a.data.length = a.bump) := by
  have short : a.slot.data.length ≤ a.slot.width := by
    cases a.slot <;> simp [Slot.data,Slot.width,bytes,little_width]
  unfold Located at h
  simp only [Arena.data,Arena.bump,Arena.sealed,List.length_append]
  omega

-- An arbitrary prefix with affordable charges must be a prefix of the
-- unique complete metered run, including its exact residual state.
theorem prefix_path {o v xs b m s q t p}
    (run : Metered o v xs b m s q t p) {r u}
    (path : Path o v xs s r u)
    (cash : charged (observed r) ≤ b)
    (room : reserved (observed r) ≤ m) :
    ∃ rest, q = r ++ rest ∧
      Metered o v xs (b-charged (observed r)) (m-reserved (observed r)) u rest t p := by
  induction path generalizing q b m with
  | nil => exact ⟨_,rfl,run⟩
  | @cons x e y r z step path ih =>
    have c : charged (observed (e::r)) = credits e + charged (observed r) ∧
        reserved (observed (e::r)) = reservation e + reserved (observed r) := by
      cases e <;> simp [charged,reserved,observed,credits,reservation]
    rw [c.1] at cash
    rw [c.2] at room
    have can : afford b m e := by unfold afford; omega
    cases run with
    | done => exact (stopped step).elim
    | refuse other bad =>
      obtain ⟨rfl,rfl⟩ := deterministic step other
      exact (bad can).elim
    | paid other _ tail =>
      obtain ⟨rfl,rfl⟩ := deterministic step other
      obtain ⟨rest,eq,run'⟩ := ih tail (by omega) (by omega)
      rw [c.1,c.2]
      exact ⟨rest,by rw [eq]; rfl, by simpa only [Nat.sub_sub] using run'⟩

theorem every_run {o v rows raw}
    (h : matchesImage o v rows raw = true)
    {xs : Input} (small : xs.length ≤ 4096) {b m q t p}
    (run : Metered o v xs b m (start o v xs) q t p) :
    q = paid v xs b m ∧ p = pending v xs b m ∧ Simulation o v xs b m t := by
  obtain ⟨u,spec⟩ := (sound h).allBudgets xs small b m
  obtain ⟨rfl,rfl,rfl⟩ := run.unique spec.run
  exact ⟨rfl,rfl,spec⟩

theorem affordable_prefix {o v rows raw}
    (h : matchesImage o v rows raw = true)
    {xs : Input} (small : xs.length ≤ 4096) {b m q t}
    (path : Path o v xs (start o v xs) q t)
    (cash : charged (observed q) ≤ b) (room : reserved (observed q) ≤ m) :
    ∃ u rest, Simulation o v xs b m u ∧ paid v xs b m = q ++ rest ∧
    t.arena.data = written (observed q) ∧
    t.arena.bump = 1024 + xs.length + reserved (observed q) ∧
    1024 + xs.length + t.arena.data.length ≤ t.arena.bump ∧
    t.arena.bump ≤ 65536 ∧
    Metered o v xs (b-charged (observed q)) (m-reserved (observed q))
      t rest u (pending v xs b m) := by
  obtain ⟨u,spec⟩ := (sound h).allBudgets xs small b m
  obtain ⟨r,first,run⟩ := prefix_path spec.run path cash room
  exact ⟨u,r,spec,first,path.updates.1,path.updates.2,
    (initialized_bytes (a:=t.arena) (base:=1024 + xs.length) (path.position rfl)).1,
    Nat.le_trans (show t.arena.bump ≤ u.arena.bump by rw [run.path.updates.2]; omega) spec.page,run⟩

theorem denied {o v rows raw}
    (h : matchesImage o v rows raw = true)
    {xs : Input} (small : xs.length ≤ 4096) {b m q t e}
    (run : Metered o v xs b m (start o v xs) q t (some e)) :
    (∃ next, Step o v xs t e next) ∧
    ¬ afford (b-charged (observed q)) (m-reserved (observed q)) e ∧
    t.arena.data = heap (settle b m (predict v xs).trace).committed ∧
    publish xs t (some e) = none := by
  obtain ⟨_,_,s⟩ := every_run h small run
  exact ⟨run.blocked.1,run.blocked.2,s.bytes,rfl⟩

end ResultWasm
