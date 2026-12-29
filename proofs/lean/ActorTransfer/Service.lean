import ActorTransfer.Boot

namespace ActorTransfer
open ActorCounter

structure Service where
  ledger : Ledger
  parent : Nat
  count : Nat
  balance : Nat
  restarts : Nat
  queue : List Job
  deriving DecidableEq, Repr

def install (o : Origin) : Service := ⟨o.account,o.left,o.count,o.fuel,0,o.queue⟩

def sound (s : Service) :=
  s.ledger = live ∧ s.parent = 185 ∧ s.count < modulus ∧ s.balance ≤ 5 ∧
  s.restarts ≤ 2 ∧ s.queue.length ≤ 65536 ∧
  (∀ j ∈ s.queue, j.expected < modulus ∧ j.steps < modulus)

theorem born : sound (install readyHost) := by
  simp [sound,install,readyHost,deferred,modulus]

inductive Cmd where
  | submit (receiver handler : Nat) (payload : Bytes)
  | pump
  deriving Repr, DecidableEq

def send (x y) := Cmd.submit 2 tickId (pack x y)

/-- Only system submissions to the worker after the unique bootstrap.
    All other routes, including another Start, fail this profile. -/
def decodeJob (dst code : Nat) (bs : Bytes) : Option Job := do
  if dst ≠ 2 ∨ code ≠ tickId then none else do
    let (x,y) ← parse bs
    return ⟨false,x,y⟩

def admitted : Cmd → Bool
  | .submit d h bs => (decodeJob d h bs).isSome
  | .pump => true

theorem wellformed {d h bs j} (q : decodeJob d h bs = some j) :
    d = 2 ∧ h = tickId ∧ j.fromParent = false ∧ j.expected < modulus ∧
    j.steps < modulus ∧ pack j.expected j.steps = bs := by
  unfold decodeJob at q
  split at q
  · contradiction
  next yes =>
    have a : d = 2 := Classical.byContradiction (fun h => yes (.inl h))
    have b : h = tickId := Classical.byContradiction (fun z => yes (.inr z))
    cases eq : parse bs with
    | none => simp [eq] at q
    | some p =>
      obtain ⟨x,y⟩ := p
      simp [eq] at q
      subst j
      exact ⟨a,b,rfl,canonical eq⟩

inductive Event where
  | invalid | full | idle
  | accepted (j : Job)
  | attempted (j : Job) (raw : Reply) (restart : Option Nat)
  deriving Repr, DecidableEq

def Event.add : Event → List Job
  | .accepted j => [j]
  | _ => []

def Event.remove : Event → List Job
  | .attempted j .. => [j]
  | _ => []

def Event.reset : Event → Nat
  | .attempted _ _ (some _) => 1
  | _ => 0

def failed (r : Reply) : Bool :=
  match r.result with
  | .value _ => false
  | _ => true

def settle (s : Service) (j : Job) (r : Reply) : Service × Event :=
  if failed r && s.restarts < 2 then
    ({s with count := 0,balance := 5,restarts := s.restarts+1},
     .attempted j r (some (s.restarts+1)))
  else
    ({s with count := r.count,balance := r.fuel},.attempted j r none)

/-- Replay from a private copy of the retained handle. A failed guest
    has already committed its stores before recovery is considered. -/
def supervise (s : Service) (j : Job) : Option (Service × Event) := do
  let grant ← s.ledger.shard
  let raw ← tick j.expected j.steps s.count grant
  let dirty := {s with count := raw.count,balance := raw.fuel}
  if failed raw && dirty.restarts < 2 then
    let id ← dirty.ledger.retained
    guard (id = 1 && dirty.ledger.moved)
    let fresh ← replayInit id initCode
    let n := dirty.restarts + 1
    return ({dirty with count := fresh,balance := grant,restarts := n},
      .attempted j raw (some n))
  return (dirty,.attempted j raw none)

def deliver (s : Service) (j : Job) :=
  settle s j (contract j.expected j.steps s.count 5)

theorem implemented {s} (ok : sound s) (j) :
    supervise s j = some (deliver s j) := by
  simp [supervise,deliver,settle,ok.1,tick_exact _ _ _ _ ok.2.2.1,live,reset_only,guard]
  split <;> rfl

theorem recovered {s} (ok : sound s) (j)
    (fail : failed (contract j.expected j.steps s.count 5) = true)
    (room : s.restarts < 2) :
    supervise s j = some ({s with count := 0,balance := 5,restarts := s.restarts+1},
      .attempted j (contract j.expected j.steps s.count 5) (some (s.restarts+1))) := by
  simp [implemented ok,deliver,settle,fail,room]

theorem no_rollback {s j} (ok : sound s) (spent : s.restarts = 2)
    (eq : j.expected = s.count) (low : 5 ≤ signedSteps j.steps) :
    let v := advance s.count 5
    supervise s j = some ({s with count := v,balance := 0},
      .attempted j ⟨v,0,.exhausted⟩ none) := by
  simp [implemented ok,deliver,settle,spent,contract,finish,eq,Nat.min_eq_right low,
    Nat.not_lt.mpr low,show 5 - (signedSteps j.steps+1) = 0 by omega]

theorem response (s j word) :
    (deliver s j).2 = .attempted j ⟨word,5-(signedSteps j.steps+1),.value word⟩ none ↔
      s.count = j.expected ∧ signedSteps j.steps < 5 ∧ word = advance s.count (signedSteps j.steps) := by
  have h := @exact_reply j.expected j.steps s.count 5 word
  rw [← h]
  unfold deliver settle
  constructor
  · split
    · simp
    simp only [Event.attempted.injEq,true_and,and_true]
    intro eq
    rw [eq]
  intro out
  have e := h.mp out
  simp [contract,finish,e.1,e.2.1,e.2.2,Nat.min_eq_left (Nat.le_of_lt e.2.1),failed]

end ActorTransfer
