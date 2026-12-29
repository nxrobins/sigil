import KvShim.Chronology
import KvIdentity.Witness

namespace KvShim
open KeyValue
open WriteShim (Signal Hooks)

/-- Service observations supplied to the branch tests. An omitted
    field belongs to a block that this call will never visit. -/
structure Facts where
  route : Route
  fault : Fault := .exports
  intent : Intent := ⟨"",[],.get⟩
  slot : Slot := ⟨0,[]⟩
  writes : List Act := []
  cleanupOK : Bool := false
  bytes : Bytes := []
  bump : Nat := 0
  delivery : List Act := []

def actions (d : Facts) : Tag → List Act
  | .stage => d.writes
  | .rename => if d.route == .stored then [.rename,.publish] else [.rename]
  | .cleanup => if d.cleanupOK then [.cleanup,.cleaned] else [.cleanup]
  | .read => [.requestRead,.readEnd d.bytes (d.route != .readFailed)]
  | .output => d.delivery
  | .remove => if d.route == .deleted then [.remove,.deleted] else [.remove]
  | _ => []

def effect (d : Facts) : Tag → Journal
  | .entry => [.enter]
  | .readGrant | .writeGrant =>
      [.grant d.intent (if d.route == .denied d.route.method then none else some d.slot)]
  | t => (actions d t).map (.action d.slot)

def reply (d : Facts) : Tag → Option Int
  | .zero => some 0
  | .copyError => some d.fault.code
  | .err403 => some (-403)
  | .err404 => some (-404)
  | .err413 => some (-413)
  | .err500 => some (-500)
  | .packed => some (pack d.bump d.bytes.length)
  | _ => none

def report (d : Facts) : Tag → Option (Int × Nat)
  | .putExit => some (0,d.bytes.length)
  | .deleteExit => some (0,0)
  | .denyExit => some (-403,0)
  | .getExit => some (pack d.bump d.bytes.length,d.bytes.length)
  | _ => none

def signal (d : Facts) (t : Tag) : Option Signal :=
  if t = .entry then some .entryAllowed
  else (report d t).map (fun p => .exit p.1 p.2)

def accepts (h : Hooks) : Signal → Bool
  | .entryAllowed => h.compiled && h.entry
  | .exit .. => h.compiled && h.exit

def trace (h : Hooks) (d : Facts) (ts : List Tag) :=
  (ts.filterMap (signal d)).filter (accepts h)

def conclude (j : Journal) (c : Int) (n : Option Nat) : Receipt :=
  ⟨j ++ [.reply c n],c⟩

/-- Interpret only a complete walk. Any missing or duplicate result
    assignment or extra diagnostic makes the comparison fail. -/
def evaluate (d : Facts) (ts : List Tag) : Option Receipt :=
  if ts.getLast? != some .returned then none else
  match ts.filterMap (reply d),ts.filterMap (report d) with
  | [c],[] => some (conclude (ts.flatMap (effect d)) c none)
  | [c],[(_,n)] => some (conclude (ts.flatMap (effect d)) c (some n))
  | _,_ => none

def summary (d : Facts) := evaluate d (sequence d.route)

/-- The public exit is separately checked against the result. In
    particular, a denied operation emits an exit and a read error does not. -/
def visible (r : Receipt) : List Signal :=
  .entryAllowed :: (observeEntry r).toList.map (fun p => .exit p.1 p.2)

theorem reveals {d result} (h : summary d = some result) :
    (sequence d.route).filterMap (signal d) = visible result := by
  obtain ⟨r,f,i,s,w,c,bs,b,es⟩ := d
  have endOf (j : Journal) (code n) :
      observeEntry (conclude j code n) = n.map (fun m => (code,m)) := by
    cases n <;> simp [observeEntry,conclude]
  cases r <;> (try cases ‹Kind›) <;>
    simp only [summary,evaluate,sequence,inputs,firstSteps,check,selected,put,get,erase,
      List.cons_append,List.nil_append,List.getLast?_cons_cons,List.getLast?_singleton,
      List.filterMap_cons,List.filterMap_nil,report,reply,Option.some.injEq,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h <;>
    cases h <;> unfold visible <;> rw [endOf] <;> rfl

end KvShim
