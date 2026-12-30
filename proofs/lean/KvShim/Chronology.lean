import KvShim.Flow

namespace KvShim
open KeyValue (Kind)
open Tag

def firstSteps : Kind → List Tag
  | .get => [getArgs,getName,entry,exports]
  | .put => [putArgs,putName,entry,exports]
  | .delete => [deleteArgs,delName,entry,exports]

def inputs (k) := firstSteps k ++ [namespaceArg,keyArg]

def check (k) := inputs k ++ (match k with
  | .get => [empty,readGrant]
  | .delete => [empty,writeGrant]
  | .put => [valueArg,filled,writeGrant])

def selected (k) := check k ++ [keyPath,holdPath]

def put := selected .put ++ [takeValue,temporary,stage]
def get := selected .get ++ [notDel,read]
def erase := selected .delete ++ [isDel,remove]

/-- A second, structured description. Only the graph interpreter chooses
    a block or a return continuation. The two must agree on all actions. -/
def sequence : Route → List Tag
  | .missingExports k => firstSteps k ++ [err500,shimDone,returned]
  | .badName k => firstSteps k ++ [namespaceArg,copyError,signed,shimDone,returned]
  | .badKey k => inputs k ++ [copyError,signed,shimDone,returned]
  | .badValue => inputs .put ++ [valueArg,copyError,signed,shimDone,returned]
  | .denied k => check k ++ [denyExit,err403] ++
      (if k = .put then [dropOption] else []) ++ [signed,shimDone,returned]
  | .writeFailed => put ++ [err500,dropPath,signed,shimDone,returned]
  | .renameFailed => put ++ [rename,cleanup,ignore,err500,dropPath,signed,shimDone,returned]
  | .stored => put ++ [rename,putExit,zero,dropPath,signed,shimDone,returned]
  | .readFailed => get ++ [err404,signed,shimDone,returned]
  | .large => get ++ [size,err413,signed,shimDone,returned]
  | .copyFailed => get ++ [size,named,output,err500,signed,shimDone,returned]
  | .delivered => get ++ [size,named,output,packed,getExit,signed,shimDone,returned]
  | .removeFailed => erase ++ [kind,err500,signed,shimDone,returned]
  | .absent => erase ++ [kind,err404,signed,shimDone,returned]
  | .deleted => erase ++ [deleteExit,zero,signed,shimDone,returned]

def tags (vs : List Visit) := (vs.map Visit.tag).filter (· != .pass)
def bound := 59
def visits (r : Route) := (walk graph r bound).getD []

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem executes (r : Route) : walk graph r bound = some (visits r) ∧
    tags (visits r) = sequence r := by
  cases r <;> (try cases ‹Kind›) <;> exact ⟨rfl,rfl⟩

theorem budget (r m) :
    walk graph r m = if (visits r).length ≤ m then some (visits r) else none :=
  KvShim.exact (executes r).1 m

theorem sharp : (visits .renameFailed).length = bound ∧
    walk graph .renameFailed (bound-1) = none := ⟨rfl,rfl⟩

def routes : List Route :=
  [.missingExports .get,.missingExports .put,.missingExports .delete,.badName .get,
   .badName .put,.badName .delete,.badKey .get,.badKey .put,
   .badKey .delete,.badValue,.denied .get,.denied .put,
   .denied .delete,.writeFailed,.renameFailed,.stored,
   .readFailed,.large,.copyFailed,.delivered,
   .removeFailed,.absent,.deleted]

theorem exhaustive (r : Route) : r ∈ routes := by
  cases r <;> (try cases ‹Kind›) <;> decide

end KvShim
