import WriteShim.Machine

namespace WriteShim
open FileWrite
open ReadHelpers (Trace atFn Done)

inductive Route where
  | exports | path | body | parent | leaf | denied | openError | success | writeError
  deriving Repr, DecidableEq

def toPath : Trace := [(0,0),(0,1),(1,0),(1,1),(1,2),(1,5),(2,0)]
def toBody := toPath ++ atFn 3 [0,1,2]
def toParent := toBody ++ atFn 3 [4,6,7,8,10,11,12,13,14]
def toLeaf := toParent ++ atFn 3 [15,17,18,19,20]
def toGrant := toLeaf ++ atFn 3 [21,23,24,25,26]
def toOpen := toGrant ++ atFn 3 [27,31,32] ++ atFn 4 [0,1,2,3,4,5,6,7,8]
def toWrite := toOpen ++ atFn 4 [10,12,13,14]
def caller : Trace := [(2,1),(1,6),(1,13),(1,8),(0,2)]
def errorEnd := atFn 3 [33,34,38,39,40,41,42,43,47] ++ caller

def Route.blocks : Route → Trace
  | .exports => [(0,0),(0,1),(1,0),(1,1),(1,3),(1,4),(1,7),(1,8),(0,2)]
  | .path => toBody ++ atFn 3 [5,47] ++ caller
  | .body => toParent.take 13 ++ atFn 3 [9,53,46,47] ++ caller
  | .parent => toParent ++ atFn 3 [16,54,45,46,47] ++ caller
  | .leaf => toLeaf ++ atFn 3 [22,55,44,45,46,47] ++ caller
  | .denied => toGrant ++ atFn 3 [28,29,30,44,45,46,47] ++ caller
  | .openError => toOpen ++ atFn 4 [11,18] ++ errorEnd
  | .success => toWrite ++ atFn 4 [15,18] ++ atFn 3 [33,35,36,37,40,41,42,43,47] ++ caller
  | .writeError => toWrite ++ atFn 4 [16,17,18] ++ errorEnd

def routes : List Route :=
  [.exports,.path,.body,.parent,.leaf,.denied,.openError,.success,.writeError]

theorem lengths : (routes.map fun r => r.blocks.length) = [9,17,22,29,35,41,57,61,62] ∧
    (routes.flatMap Route.blocks).eraseDups.length = 83 := by decide +kernel

structure Result where
  route : Route
  outcome : Outcome
  log : List Action
  deriving Repr, DecidableEq

def Result.done (r : Result) : Done Frame := ⟨⟨.result r.outcome,r.log⟩,r.route.blocks⟩

def entered : List Action := [.model (.mediate .enter),.inside .exports]
def pathInput := entered ++ [.inside .arguments,.inside .string]
def bodyInput := pathInput ++ [.inside .bytes]
def looked (s l) := bodyInput ++ [.model (.mediate (.parent s)),.model (.mediate (.resolved l))]
def checkedAt (s : String) (o : Object) (b : Bool) :=
  looked s (.found o) ++ [.inside .grants,.model (.mediate (.check o.path b))]
def opening (s o) := checkedAt s o true ++ [.inside .new,.inside .writable,.inside .create,
  .inside .truncate,.inside .noFollow,.model (.mediate (.openUnix o.path))]

def cleanup (l : List Action) : List Action :=
  l ++ [.inside .joined] ++ [.inside .parent] ++ [.inside .buffer] ++ [.inside .name]

def early (r : Route) (log : List Action) (f : Fault) : Result :=
  ⟨r,.early f,log ++ [.model (.refused f false)]⟩

def rejected (r : Route) (log : List Action) (f : Fault) : Result :=
  ⟨r,.rejected f,cleanup (log ++ [.exit f.code 0]) ++ [.model (.refused f true)]⟩

def finished (s : String) (o actual : Object) (xs : Bytes) (t : Transfer) : Result :=
  let l := opening s o ++ [.model (.truncate actual)] ++
    t.events.map (fun e => Action.model (.io e)) ++ [.model (.io (.drop actual))]
  let count := if t.status = .ok then xs.length.toUInt32.toNat else 0
  ⟨if t.status = .ok then .success else .writeError,.transferred t.status xs.length,
    cleanup (l ++ [.exit t.status.code count]) ++ [.model (.io (.reply t.status.code))]⟩

def afterGrant (c : Call) (s : String) (xs : Bytes) (o : Object) : Result :=
  if c.request.allows o.path then
    match c.openAt o.path with
    | .loop => rejected .openError (opening s o) .noFollow
    | .absent | .other => rejected .openError (opening s o) .openIO
    | .opened id => finished s o id xs (writeAll id xs c.turns)
  else rejected .denied (checkedAt s o false) .denied

def afterLookup (c : Call) (s : String) (xs : Bytes) : Result :=
  match c.resolve s with
  | .unresolved => early .parent (looked s .unresolved ++ [.inside .buffer,.inside .name]) .unresolved
  | .noName =>
    early .leaf (looked s .noName ++ [.inside .parent,.inside .buffer,.inside .name]) .noName
  | .found o => afterGrant c s xs o

def afterText (c : Call) (m : Bytes) (s : String) : Result :=
  match copy m bodyCap c.request.guest.body with
  | .error f => early .body (bodyInput ++ [.inside .name]) f
  | .ok xs => afterLookup c s xs

def normal (c : Call) : Result :=
  match c.request.guest.memory,c.request.guest.bumpExport with
  | some m,true =>
    match text (copy m pathCap c.request.guest.path) with
    | .error f => early .path pathInput f
    | .ok s => afterText c m s
  | _,_ => early .exports entered .exports

end WriteShim
