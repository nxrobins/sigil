import ActorCounter.Iteration

namespace ActorCounter

structure Msg where
  sender : Option Nat
  receiver : Nat
  label : String
  handler : Nat
  payload : Bytes
  deriving DecidableEq, Repr

def request (x y : Nat) : Msg := ⟨none,1,"Tick",635662282,pack x y⟩

structure Authority where
  owner : Nat
  cap : Nat
  units : Nat
  floor : Nat
  restarts : Nat
  deriving DecidableEq, Repr

def root (budget : Nat) : Authority := ⟨1,0,budget,8,0⟩

structure State where
  queue : List Msg
  count : Nat
  balance : Nat
  auth : Authority
  deriving DecidableEq, Repr

def initial (budget : Nat) : State := ⟨[],0,budget,root budget⟩
def capacity : Nat := 65536

def Valid (s : State) (b : Nat) : Prop :=
  s.auth = root b ∧ s.count < modulus ∧ s.balance ≤ b ∧
  s.queue.length ≤ capacity ∧ ∀ m ∈ s.queue, m.receiver = 1

inductive Delivery where
  | badHandler | badLength
  | guest (r : Result)
  deriving DecidableEq, Repr

def delivered : Delivery → Bool
  | .guest (.value _) => true
  | _ => false

def commit (s : State) (r : Reply) : State × Delivery :=
  ({s with count := r.count, balance := r.fuel}, .guest r.result)

/-- Called after dequeuing the head. Routing uses the numeric handler,
    while the caller-supplied sender and label are only audit data. -/
def dispatch (s : State) (m : Msg) : State × Delivery :=
  if m.handler ≠ reviewed.handler then (s,.badHandler) else
  match parse m.payload with
  | none => (s,.badLength)
  | some (x,y) => commit s (contract x y s.count s.auth.units)

def invoke (s : State) (m : Msg) : Option (State × Delivery) :=
  if m.handler ≠ reviewed.handler then some (s,.badHandler) else
  match parse m.payload with
  | none => some (s,.badLength)
  | some (x,y) => (execute x y s.count s.auth.units).map (commit s)

theorem actual {s : State} (bound : s.count < modulus) (m) :
    invoke s m = some (dispatch s m) := by
  unfold invoke dispatch
  split
  · rfl
  cases h : parse m.payload with
  | none => rfl
  | some pair => obtain ⟨x,y⟩ := pair; simp [execute_exact _ _ _ _ bound]

theorem routed {s : State} {m : Msg} {x y}
    (target : m.handler = reviewed.handler) (ok : parse m.payload = some (x,y)) :
    dispatch s m = commit s (contract x y s.count s.auth.units) := by
  simp [dispatch,target,ok]

theorem envelope (s : State) (m : Msg) (sender label) :
    dispatch s {m with sender, label} = dispatch s m := by rfl

theorem malformed (s : State) (m : Msg) (length : m.payload.length ≠ 16) :
    dispatch s m = (s,if m.handler = reviewed.handler then .badLength else .badHandler) := by
  unfold dispatch parse
  split <;> simp_all

theorem authorized {s : State} {b} (good : Valid s b) (m : Msg) :
    Valid (dispatch s m).1 b ∧ (dispatch s m).1.queue = s.queue := by
  unfold dispatch
  split
  · exact ⟨good,rfl⟩
  cases h : parse m.payload with
  | none => exact ⟨good,rfl⟩
  | some pair =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨auth,count,_,rest⟩ := good
    have budget : s.auth.units = b := by rw [auth];rfl
    have z := charge_bound x y s.count s.auth.units count
    exact ⟨⟨auth,z.1,Nat.le_trans z.2.1 (Nat.le_of_eq budget),rest⟩,rfl⟩

theorem successful (s : State) (m : Msg) (w : Nat) :
    (dispatch s m).2 = .guest (.value w) ↔
    m.handler = reviewed.handler ∧ ∃ y, parse m.payload = some (s.count,y) ∧
      signedSteps y < s.auth.units ∧ w = advance s.count (signedSteps y) := by
  unfold dispatch
  by_cases target : m.handler = reviewed.handler
  · cases h : parse m.payload with
    | none => simp [target]
    | some pair =>
      obtain ⟨x,y⟩ := pair
      simp [target,commit,exact_reply,eq_comm]
      constructor
      · exact fun ⟨a,b,c⟩ => ⟨y,⟨a,rfl⟩,b,c⟩
      · rintro ⟨_,⟨a,rfl⟩,b,c⟩; exact ⟨a,b,c⟩
  simp [target]

theorem stale_state {s : State} (m : Msg) {x y} (id : m.handler = reviewed.handler)
    (parsed : parse m.payload = some (x,y)) (wrong : s.count ≠ x) :
    dispatch s m = ({s with balance := s.auth.units}, .guest .stale) := by
  simp [routed id parsed,contract,wrong,commit]

theorem partial_commit {s : State} {x y} (bound : x < modulus) (fits : y < modulus)
    (matchCount : s.count = x) (low : s.auth.units ≤ signedSteps y) :
    dispatch s (request x y) =
    ({s with count := advance x s.auth.units,balance := 0}, .guest .exhausted) := by
  have z := routed (s:=s) (m:=request x y) rfl (parse_pack bound fits)
  rw [z,matchCount]
  simp [contract,finish,commit,Nat.min_eq_right low,Nat.not_lt.mpr low,
    show s.auth.units - (signedSteps y + 1) = 0 by omega]

end ActorCounter
