import ParserSecurity.Authority

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Every reached instruction, including a branch, label end, return or
-- arithmetic operation, retains the stack, continuations and local state.
structure Tick where
  before : State
  action : Request
  signal : Signal
  accepted : Bool
  after : State

def commit (s : State) (e : Signal) (t : State) : Tick := ⟨s,request s,e,true,t⟩
def denial (s : State) (e : Signal) : Tick := ⟨s,request s,e,false,s⟩

def respond (r : Request) (mem : RAM) : RAM :=
  match r with
  | .store p data => paint mem p data
  | _ => mem

def Tick.update (mem : RAM) (tick : Tick) :=
  if tick.accepted then respond tick.action mem else mem

def Protected (o : Order) (xs : Input) (tick : Tick) :=
  Valid xs tick.before.arena ∧ Valid xs tick.after.arena ∧
  tick.action = request tick.before ∧
  Source o xs tick.before.arena tick.action tick.signal ∧
  ∀ ram, Permit o xs tick.before.arena (page ram xs tick.before.arena) tick.action tick.signal ∧
    Tick.update (page ram xs tick.before.arena) tick = page ram xs tick.after.arena

theorem effect_of_step {o v xs s e t} (step : Step o v xs s e t) (valid : Valid xs s.arena)
    (ram : RAM) : respond (request s) (page ram xs s.arena) = page ram xs t.arena := by
  have src := source step
  have ok := permitted src valid.located ram
  rw [page_update step]
  generalize request s = r at src ok ⊢
  cases src <;> first
    | rw [respond,ok.1]; rfl
    | funext i
      exact (frame _ (by simp [writes]; omega)).symm

theorem protected_step {o v xs s e t} (step : Step o v xs s e t) (valid : Valid xs s.arena) :
    Protected o xs (commit s e t) :=
  ⟨valid,preserve step valid,rfl,source step,fun ram =>
    ⟨permitted (source step) valid.located ram,effect_of_step step valid ram⟩⟩

theorem protected_denial {o v xs s e t b m} (step : Step o v xs s e t)
    (valid : Valid xs s.arena) (bad : ¬afford b m e) :
    Protected o xs (denial s e) ∧
    ((request s = .call 0 [1] ∧ e = .pay ∧ b = 0) ∨
      ∃ n, request s = .call 4 [n] ∧ e = .alloc n ∧ (n = 1 ∨ n = 12) ∧ m < n) :=
  ⟨⟨valid,valid,rfl,source step,fun ram => ⟨permitted (source step) valid.located ram,rfl⟩⟩,
    refusal step bad⟩

inductive Walk (o : Order) (xs : Input) : State → Tape → List Tick → State → Prop where
  | nil {s} : Walk o xs s [] [] s
  | cons {s e t q ts u} : Step o .aligned xs s e t → Walk o xs t q ts u →
      Walk o xs s (e::q) (commit s e t::ts) u

theorem exists_walk {o xs s q t} (path : Path o .aligned xs s q t) :
    ∃ ts, Walk o xs s q ts t := by
  induction path with
  | nil => exact ⟨_,.nil⟩
  | cons step _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.cons step w⟩

theorem Walk.path {o xs s q ts t} (walk : Walk o xs s q ts t) :
    Path o .aligned xs s q t := by
  induction walk with
  | nil => exact .nil
  | cons step _ ih => exact .cons step ih

theorem Walk.length {o xs s q ts t} (walk : Walk o xs s q ts t) : ts.length = q.length := by
  induction walk <;> simp_all

theorem Walk.safe {o xs s q ts t} (walk : Walk o xs s q ts t) (valid : Valid xs s.arena) :
    Valid xs t.arena ∧ (∀ tick ∈ ts, Protected o xs tick) ∧
    ∀ ram, ts.foldl Tick.update (page ram xs s.arena) = page ram xs t.arena := by
  induction walk with
  | nil => exact ⟨valid,by simp,fun _ => rfl⟩
  | cons step _ ih =>
    obtain ⟨final,each,update⟩ := ih (preserve step valid)
    have op := protected_step step valid
    refine ⟨final,List.forall_mem_cons.mpr ⟨op,each⟩,fun ram => ?_⟩
    exact (congrArg (fun init => List.foldl Tick.update init _) (op.2.2.2.2 ram).2).trans (update ram)

theorem Walk.same {o xs s q ts t q' ts' t'}
    (w : Walk o xs s q ts t) (other : Walk o xs s q' ts' t') (clock : q.length = q'.length) :
    q = q' ∧ ts = ts' ∧ t = t' := by
  induction w generalizing q' ts' t' with
  | nil =>
    cases other with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons => simp at clock
  | cons step _ ih =>
    cases other with
    | nil => simp at clock
    | cons next tail =>
      obtain ⟨rfl,rfl⟩ := deterministic step next
      obtain ⟨rfl,rfl,rfl⟩ := ih tail (Nat.succ.inj clock)
      exact ⟨rfl,rfl,rfl⟩

theorem full_length {o xs s q ts t q' ts' w a}
    (path : Walk o xs s q ts t) (completed : Walk o xs s q' ts' (.returned w a)) :
    q.length ≤ q'.length := by
  induction path generalizing q' ts' with
  | nil => exact Nat.zero_le _
  | cons step _ ih =>
    cases completed with
    | nil => exact (stopped step).elim
    | cons next tail =>
      obtain ⟨rfl,rfl⟩ := deterministic step next
      exact Nat.succ_le_succ (ih tail)

end ParserSecurity
