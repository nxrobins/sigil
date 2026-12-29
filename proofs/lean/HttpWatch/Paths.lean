import HttpWatch.Listing
import HttpWatch.Receiver

namespace HttpWatch.Listing

def start : List Nat := [0,1,2,3,6,7,8,9,10,11,12]
def finish : List Nat := [47,30,31,32,33,34,35,36,37,38]
def loop (n : Nat) := start ++ [15,16,17,18] ++
  (List.replicate n [19,20,22,24,25,46,45,44]).flatten ++ [19,20]

def blocks : Mode → List Nat
  | .full => [0,1,2,3,4,5,32,33,50,34,51,35,52,36,53,37,54,38]
  | .failed => start ++ [13,14,30,31,32,33,50,34,35,36,37,38]
  | .reply n => loop n ++ [22,24,25,27,49,48] ++ finish
  | .error n => loop n ++ [22,24,26,49] ++ finish
  | .exhausted => loop 7 ++ [23,28,29,38]
  | .worker => [0,1,2,3,4,5,6,7,16,15,14,10]
  | .guardDrop => [0,1]
  | .body => [0,1,2,3]

def sites (g : Graph) (m : Mode) (path : List Nat) : List Mark :=
  path.filterMap fun i => do
    let fn ← g[m.fn]?
    let (tag,_) ← fn[i]?
    if tag = .skip then none else some tag

def setup : List Mark := [.cloneGrants,.channel,.reserve,.cap]
def prepared := setup ++ [.cloneSender,.spawn,.checkSpawn]
def renewals (n : Nat) := prepared ++ [.dropTx,.budget] ++
  (List.replicate n [Mark.nextWindow,.receive,.renew]).flatten ++ [.nextWindow]

def marks : Mode → List Mark
  | .full => setup ++ [.subtract,.reject,.dropRx,.dropTx,.returned]
  | .failed => prepared ++ [.subtract,.reject,.dropRx,.dropTx,.returned]
  | .reply n => renewals n ++ [.receive,.answer,.dropRx,.returned]
  | .error n => renewals n ++ [.receive,.reject,.dropRx,.returned]
  | .exhausted => renewals 7 ++ [.reject,.dropRx,.returned]
  | .worker => [.fetch,.callback,.done,.dropGuard,.dropSender]
  | .guardDrop => [.subtract]
  | .body => [.heartbeat,.readBody]

def checks (m : Mode) :=
  route graph m == some (blocks m) && sites graph m (blocks m) == marks m &&
  decide ((blocks m).length ≤ 81)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem enumerated (m : Mode) : checks m = true := by
  have each (n : Fin 7) :
      n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  cases m with
  | reply n | error n =>
    rcases each n with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  | _ => decide +kernel

theorem exact (m : Mode) :
    route graph m = some (blocks m) ∧ sites graph m (blocks m) = marks m ∧
    (blocks m).length ≤ 81 := by
  simpa [checks,and_assoc] using enumerated m

theorem tight : (blocks (.reply 6)).length = 81 ∧
    walk graph.head! (.reply 6) 80 0 0 = none := by decide +kernel

def completion (n : Fin 7) : Stop → Mode
  | .done _ => .reply n
  | _ => .error n

theorem terminal {r : Rx} {w} (part : r.consumed <+: mail w)
    (bound : w.beats ≤ 6) {n outcome} (closed : r = .closed n outcome) :
    ∃ k : Fin 7, k.val = n ∧ let m := completion k outcome
      m ≠ Mode.exhausted ∧ m.hops = n ∧
      (match outcome with | .done _ => Mark.answer | _ => .reject) ∈ marks m ∧
      route graph m = some (blocks m) := by
  subst r
  let k : Fin 7 := ⟨n, Nat.lt_succ_of_le (windows part bound).1⟩
  refine ⟨k,rfl,?_,?_,?_,(exact _).1⟩
  · cases outcome <;> simp [completion]
  · cases outcome <;> rfl
  · cases outcome <;> simp [marks,completion]

end HttpWatch.Listing
