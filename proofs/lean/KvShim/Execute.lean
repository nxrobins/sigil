import KvShim.Refinement

namespace KvShim
open KeyValue
open KvIdentity (Session view)
open WriteShim (Hooks Signal)

structure Report where
  path : List Visit
  receipt : Receipt
  signals : List (Kind × Signal)
  deriving Repr, DecidableEq

def runAt (g : Graph) (x : KvIdentity.Context) (c : Call) (v : Service) (db : Store)
    (h : Hooks) (fuel : Nat) : Option Report := do
  let d ← classify x c v db
  let vs ← walk g d.route fuel
  let y ← evaluate d (tags vs)
  return ⟨vs,y,(trace h d (tags vs)).map (d.route.method,·)⟩

def evidence (i : Session) := facts i.context i.request i.service (view i.disk)
def path (i : Session) := visits (evidence i).route

def expected (i : Session) (h : Hooks) : Report :=
  ⟨path i,i.result,((visible i.result).filter (accepts h)).map (i.method,·)⟩

def execute (g : Graph) (i : Session) :=
  runAt g i.context i.request i.service (view i.disk)

theorem meaning (i : Session) :
    classify i.context i.request i.service (view i.disk) = some (evidence i) ∧
    (evidence i).route.method = i.method ∧ summary (evidence i) = some i.result := by
  have spec := total i.context i.request i.service (view i.disk)
  have m : KvIdentity.kind i.request.method = i.method := by
    unfold KvIdentity.Session.request call
    cases i.method <;> rfl
  exact ⟨spec.1,spec.2.1.trans m,spec.2.2⟩

theorem relation (i : Session) (h n) :
    execute graph i h n = if (path i).length ≤ n then some (expected i h) else none := by
  obtain ⟨cls,methodEq,em⟩ := meaning i
  have exitEq := reveals em
  unfold summary at em
  simp only [execute,runAt,cls,Option.bind_eq_bind,Option.bind_some,budget,path]
  split
  · simp only [Option.bind_some,(executes _).2,em,trace,exitEq,methodEq]
    rfl
  · rfl

theorem completed (i : Session) (h) : execute graph i h bound = some (expected i h) := by
  rw [relation]
  have hz := budget (evidence i).route bound
  rw [(executes _).1] at hz
  unfold path
  split
  · rfl
  · rename_i short
    rw [if_neg short] at hz
    cases hz

theorem output_signal (h r) : (visible r).filter (accepts h) =
    WriteShim.events h (observeEntry r).toList := by
  cases h with
  | mk c e x =>
    cases c <;> cases e <;> cases x <;> cases hx : observeEntry r <;>
      simp [visible,accepts,WriteShim.events,hx]

theorem trace_eq (i h) :
    (expected i h).signals =
      (WriteShim.events h (observeEntry i.result).toList).map (i.method,·) :=
  congrArg (List.map (i.method,·)) (output_signal ..)

theorem disabled (i a b) : (expected i ⟨false,a,b⟩).signals = [] := by
  rw [trace_eq]; rfl

theorem same_signal {i j : Session} (h) (methodEq : i.method = j.method)
    (same : KvIdentity.visible i.result = KvIdentity.visible j.result) :
    (expected i h).receipt.code = (expected j h).receipt.code ∧
    (expected i h).signals = (expected j h).signals := by
  have e := Prod.mk.inj same
  rw [trace_eq,trace_eq,e.2,methodEq]
  exact ⟨e.1,rfl⟩

def nameAt : Tag → Option Kind
  | .getName => some .get
  | .putName => some .put
  | .delName => some .delete
  | _ => none

theorem named_method (i) : (tags (path i)).filterMap nameAt = [i.method] := by
  rw [path,(executes _).2,←(meaning i).2.1]
  cases (evidence i).route <;> (try cases ‹Kind›) <;> rfl

end KvShim
