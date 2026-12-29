import RuntimeImports.Memory

namespace RuntimeImports

/-- The arguments to the six blocked callbacks are erased after type
    checking. None is inspected by the tool host. -/
inductive Request where
  | debit (amount : Int32)
  | marker
  | alloc (size : Int32) (observed : Access)
  | blocked (op : Blocked)
  deriving DecidableEq, Repr

def Request.op : Request → Op
  | .debit _ => .debit
  | .marker => .marker
  | .alloc .. => .alloc
  | .blocked b => .blocked b

structure State where
  heap : Heap
  fuel : Nat
  deriving DecidableEq, Repr

def State.valid (s : State) (limit : Nat) :=
  s.heap.fits limit ∧ s.fuel < 2^64

inductive Event where
  | paid (k : Nat)
  | negative
  | exhausted
  | marker
  | allocation (route : Route) (size : Nat)
  | unavailable (b : Blocked)
  deriving DecidableEq, Repr

def Event.cost : Event → Nat
  | .paid n => n
  | _ => 0

def Event.ok : Event → Bool
  | .paid _ | .marker => true
  | .allocation r _ => r.success
  | _ => false

def Event.next (e : Event) (s : State) : State :=
  match e with
  | .paid n => {s with fuel := s.fuel - n}
  | .allocation r n => {s with heap := r.commit s.heap n}
  | _ => s

def step (limit : Nat) (s : State) : Request → Event
  | .debit n =>
    if n.toInt < 0 then .negative
    else if s.fuel < n.toInt.toNat then .exhausted else .paid n.toInt.toNat
  | .marker => .marker
  | .alloc n a => .allocation (plan s.heap limit n a) n.toInt.toNat
  | .blocked b => .unavailable b

def after (limit s q) := (step limit s q).next s

variable {l : Nat} {s : State} {q : Request}

theorem overrun : step l s q = .exhausted ↔
    ∃ n, q = .debit n ∧ 0 ≤ n.toInt ∧ s.fuel < n.toInt.toNat := by
  cases q <;> simp only [step] <;> (repeat' split) <;> simp_all <;> omega

theorem refused (h : (step l s q).ok = false) :
    (after l s q).fuel = s.fuel ∧ (after l s q).heap.bump = s.heap.bump := by
  cases q with
  | alloc n a => exact ⟨rfl,(failure (n:=n) (a:=a) (limit:=l) (h:=s.heap) h).1⟩
  | debit n => simp only [after,step] at h ⊢; (repeat' split) <;> simp_all [Event.next,Event.ok] <;> grind
  | _ => exact ⟨rfl,rfl⟩

theorem progress (l s q) :
    let t := after l s q
    t.fuel + (step l s q).cost = s.fuel ∧ s.heap.bump ≤ t.heap.bump ∧ s.heap.size ≤ t.heap.size := by
  cases q with
  | alloc n a => exact ⟨rfl,no_shrink s.heap l n a⟩
  | debit n =>
    simp only [after,step]
    (repeat' split) <;> simp only [Event.next,Event.cost] <;> omega
  | _ => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem preserved (v : s.valid l) (q : Request) : (after l s q).valid l := by
  have lt : (after l s q).fuel < 2^64 := by
    have := (progress l s q).1
    have := v.2
    omega
  refine ⟨?_,lt⟩
  cases q with
  | alloc n a => exact fits (n:=n) (a:=a) v.1
  | debit n => simp only [after,step]; (repeat' split) <;> exact v.1
  | _ => exact v.1

/-- Classification of a trap caught during tool entry uses the sticky
    overrun flag. The earlier instantiation boundary always reports a trap. -/
inductive Stage where
  | start | entry
  deriving DecidableEq, Repr

inductive Reply where
  | done (value : Option Nat)
  | trap
  | outOfFuel (reported : Nat)
  deriving DecidableEq, Repr

def reply (p : Stage) (budget : Nat) (s : State) (e : Event) : Reply :=
  if e.ok then
    match e with
    | .allocation .. => .done (some s.heap.bump)
    | _ => .done none
  else if p = .entry ∧ e = .exhausted then .outOfFuel budget else .trap

theorem counted {p k b} : reply p b s (step l s q) = .outOfFuel k ↔
    p = .entry ∧ b = k ∧ ∃ n, q = .debit n ∧ 0 ≤ n.toInt ∧ s.fuel < n.toInt.toNat := by
  rw [← overrun (l:=l)]
  cases step l s q <;> cases p <;> simp [reply,Event.ok] <;> split <;> simp

theorem exact_debit (l s n) (nn : 0 ≤ n.toInt) (paid : n.toInt.toNat ≤ s.fuel) :
    step l s (.debit n) = .paid n.toInt.toNat ∧
    after l s (.debit n) = {s with fuel := s.fuel - n.toInt.toNat} := by
  simp only [after,step,if_neg (Int.not_lt.mpr nn),if_neg (Nat.not_lt.mpr paid),Event.next,and_self]

theorem never (p b l s op) :
    let e := step l s (.blocked op)
    e = .unavailable op ∧ reply p b s e = .trap ∧ e.next s = s := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem marker (p b l s) :
    reply p b s (step l s .marker) = .done none ∧ after l s .marker = s := ⟨rfl,rfl⟩

end RuntimeImports
