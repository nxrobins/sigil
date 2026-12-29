import ActorTransfer.Worker

namespace ActorTransfer
open ActorCounter

/-- Two table slots and the host ownership bits. The child also retains
    its init argument, a reference to the same slot. -/
structure Ledger where
  parent : Nat
  shard : Option Nat
  held : Bool
  moved : Bool
  retained : Option Nat
  deriving Repr, DecidableEq

def seeded (grant : Nat) : Ledger := ⟨grant,none,false,false,none⟩
def splitOff (a : Ledger) (k : Nat) : Option Ledger :=
  if a.shard.isNone && k ≤ a.parent then
    some {a with parent := a.parent-k, shard := some k, held := true}
  else none

def give (a : Ledger) (id : Nat) : Option Ledger :=
  if id = 1 && a.shard.isSome && a.held && !a.moved then
    some {a with held := false, moved := true, retained := some id}
  else none

def Conserved (n : Nat) (a : Ledger) :=
  a.parent + a.shard.getD 0 = n ∧
  (a.held = true ∨ a.moved = true ↔ a.shard.isSome = true) ∧
  ¬(a.held = true ∧ a.moved = true) ∧
  a.retained = (if a.moved then some 1 else none)

instance (n a) : Decidable (Conserved n a) := by unfold Conserved; infer_instance

theorem split_exact {n k a} (h : splitOff (seeded n) k = some a) :
    k ≤ n ∧ a = ⟨n-k,some k,true,false,none⟩ ∧ Conserved n a ∧
    (∀ q, splitOff a q = none) := by
  simp [splitOff,seeded] at h
  obtain ⟨le,rfl⟩ := h
  simp [le,Conserved,splitOff,Nat.sub_add_cancel]

theorem transfer_exact {n k a t id} (h : splitOff (seeded n) k = some a)
    (g : give a id = some t) :
    id = 1 ∧ t = ⟨n-k,some k,false,true,some 1⟩ ∧ Conserved n t ∧
    (∀ q, give t q = none ∧ splitOff t q = none) := by
  obtain ⟨le,rfl,_⟩ := split_exact h
  simp [give] at g
  obtain ⟨rfl,rfl⟩ := g
  simp [Conserved,splitOff,give,Nat.sub_add_cancel le]

theorem refused (n k : Nat) (over : n < k) : splitOff (seeded n) k = none := by
  simp [splitOff,seeded,over]

def live : Ledger := ⟨187,some 5,false,true,some 1⟩

theorem unique_move : Conserved 192 live ∧
    (∀ q, give live q = none ∧ splitOff live q = none) :=
  (transfer_exact (n:=192) (k:=5) (id:=1) (a:=⟨187,some 5,true,false,none⟩)
    (t:=live) rfl rfl).2.2

structure Job where
  fromParent : Bool
  expected : Nat
  steps : Nat
  deriving DecidableEq, Repr

def deferred : Job := ⟨true,3,1⟩

/-- Wait edges for this closed pair. A pending send is asynchronous. -/
inductive Role where
  | main | worker
  deriving Repr, DecidableEq

def rank : Role → Nat
  | .main => 1
  | .worker => 0

def mayWait (caller callee : Role) := decide (rank callee < rank caller)

theorem wait_direction (a b) :
    mayWait a b = true ↔ a = .main ∧ b = .worker := by
  cases a <;> cases b <;> decide

theorem no_cycle (a b) (ok : mayWait a b = true) :
    mayWait b a = false ∧ mayWait b b = false := by
  obtain ⟨rfl,rfl⟩ := (wait_direction _ _).mp ok
  decide

end ActorTransfer
