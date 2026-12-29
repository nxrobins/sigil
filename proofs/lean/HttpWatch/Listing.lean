namespace HttpWatch.Listing

inductive Mark where
  | cloneGrants | channel | reserve | cap | subtract | reject | cloneSender
  | skip | spawn | checkSpawn | dropTx | budget | nextWindow | invalid | receive
  | answer | dropRx | returned | renew | fetch | callback | done | dropGuard
  | dropSender | heartbeat | readBody
  deriving Repr, DecidableEq

abbrev Graph := List (List (Mark × List Nat))

/-- Indexed by function and original basic block. Invalid entries
    retain the indices of cleanup and unreachable blocks. -/
def graph : Graph :=
  [
  [(.cloneGrants,[1]),(.channel,[2]),(.reserve,[3]),(.cap,[6,4]),
   (.subtract,[5]),(.reject,[32]),(.cloneSender,[7]),(.skip,[8]),
   (.skip,[9]),(.skip,[10]),(.spawn,[11]),(.checkSpawn,[12]),
   (.skip,[15,13]),(.subtract,[14]),(.reject,[30]),(.dropTx,[16]),
   (.budget,[17]),(.skip,[18]),(.skip,[19]),(.nextWindow,[20]),
   (.skip,[23,22,21]),(.invalid,[]),(.receive,[24]),(.reject,[28]),
   (.skip,[25,26,21]),(.skip,[46,27,21]),(.reject,[49]),(.answer,[49]),
   (.dropRx,[29]),(.skip,[38]),(.skip,[31]),(.skip,[32]),
   (.dropRx,[33]),(.skip,[34,50]),(.skip,[35,51]),(.skip,[36,52]),
   (.skip,[37,53]),(.skip,[38,54]),(.returned,[]),(.invalid,[]),
   (.invalid,[]),(.invalid,[]),(.invalid,[]),(.invalid,[]),
   (.renew,[19]),(.skip,[44]),(.skip,[45,44,21]),(.skip,[30]),
   (.skip,[47]),(.skip,[48,47,21]),(.dropTx,[34]),(.skip,[35]),
   (.skip,[36]),(.skip,[37]),(.skip,[38]),(.invalid,[]),
   (.invalid,[]),(.invalid,[]),(.invalid,[]),(.invalid,[]),
   (.invalid,[]),(.invalid,[]),(.invalid,[]),(.invalid,[]),
   (.invalid,[]),(.invalid,[]),(.invalid,[])],
  [(.skip,[1]),(.skip,[2]),(.fetch,[3]),(.callback,[4]),
   (.done,[5]),(.skip,[6]),(.dropGuard,[7]),(.skip,[16]),
   (.invalid,[]),(.invalid,[]),(.skip,[]),(.invalid,[]),
   (.invalid,[]),(.invalid,[]),(.dropSender,[10]),(.skip,[14]),
   (.skip,[15]),(.invalid,[]),(.invalid,[]),(.invalid,[]),
   (.invalid,[]),(.invalid,[]),(.invalid,[])],
  [(.subtract,[1]),(.skip,[])],
  [(.heartbeat,[1]),(.skip,[2]),(.readBody,[3]),(.skip,[]),
   (.invalid,[]),(.invalid,[]),(.invalid,[])]]

inductive Mode where
  | full | failed | reply (n : Fin 7) | error (n : Fin 7)
  | exhausted | worker | guardDrop | body
  deriving DecidableEq, Repr

def Mode.fn : Mode → Nat
  | .worker => 1
  | .guardDrop => 2
  | .body => 3
  | _ => 0

def Mode.hops : Mode → Nat
  | .reply n | .error n => n.val
  | .exhausted => 7
  | _ => 0

/-- Select a switch arm from the previous atomic value, spawn result,
    remaining receive windows, received discriminants and move flags.
    A processed Hop was necessarily Ok, including at block 46. -/
def branch (m : Mode) (round pc : Nat) : Nat :=
  match pc with
  | 3 | 34 | 35 | 36 | 37 => if m = .full then 1 else 0
  | 12 => if m = .failed then 1 else 0
  | 20 => if round < 7 then 1 else 0
  | 24 => if round < m.hops then 0 else match m with | .error _ => 1 | _ => 0
  | 25 => if round < m.hops then 0 else 1
  | 33 => if m = .full ∨ m = .failed then 1 else 0
  | 46 => 0
  | 49 => match m with | .error _ => 1 | _ => 0
  | _ => 0

def walk (fn : List (Mark × List Nat)) (m : Mode) :
    Nat → Nat → Nat → Option (List Nat)
  | 0,_,_ => none
  | fuel+1,pc,k => do
    let (tag,edges) ← fn[pc]?
    guard (tag ≠ .invalid)
    if edges.isEmpty then return [pc]
    let next ← edges[branch m k pc]?
    return pc :: (← walk fn m fuel next (if tag = .renew then k+1 else k))

def route (g : Graph) (m : Mode) : Option (List Nat) := do
  let fn ← g[m.fn]?
  walk fn m 81 0 0

end HttpWatch.Listing
