import KeyValue.Memory
import KeyValue.Decode
import FileWrite.Service

namespace KeyValue

structure Cell where
  published : Option Bytes := none
  temporary : Option Bytes := none
  deriving DecidableEq, Repr

abbrev Store := Slot → Cell

def replace (db : Store) (s : Slot) (cell : Cell) : Store :=
  fun k => if k = s then cell else db k

/-- A particular service history, including the possibility of a failed
    read after observing a prefix, and failure of best-effort removal. -/
structure Service where
  readFailure : Option Nat := none
  resource : Resource := {}
  openOK : Bool := true
  turns : List FileWrite.Turn := []
  renameOK : Bool := true
  cleanupOK : Bool := true
  deleteOK : Bool := true
  deriving DecidableEq, Repr

/-- Internal effects are scoped to one selected slot. A handle reply is
    the result of the temporary file operation, not a guest reply. -/
inductive Act where
  | requestRead | readEnd (seen : Bytes) (complete : Bool)
  | growTo (size : Nat) | bumpTo (endPos : Nat) | copyTo (ptr : Nat) (data : Bytes)
  | openTemp | truncate | handle (e : FileWrite.Event)
  | rename | publish | cleanup | cleaned
  | remove | deleted
  deriving DecidableEq, Repr

def update (c : Cell) : Act → Cell
  | .truncate => {c with temporary := some []}
  | .handle (.commit _ xs) => {c with temporary := some (c.temporary.getD [] ++ xs)}
  | .publish => ⟨c.temporary,none⟩
  | .cleaned => {c with temporary := none}
  | .deleted => {c with published := none}
  | _ => c

def change (i : Input) : Act → Input
  | .growTo n => {i with memory := grow i n}
  | .bumpTo n => {i with bump := n}
  | .copyTo p bs => {i with memory := paste i.memory p bs}
  | _ => i

def applyCell (c : Cell) (es : List Act) := es.foldl update c
def applyInput (i : Input) (es : List Act) := es.foldl change i

theorem cell_append (c a b) :
    applyCell c (a ++ b) = applyCell (applyCell c a) b := List.foldl_append
theorem input_append (i a b) :
    applyInput i (a ++ b) = applyInput (applyInput i a) b := List.foldl_append

structure Result where
  events : List Act
  code : Int
  deriving DecidableEq, Repr

/-- Abstract handle identity within this call, indexed by selected slot.
    It is not a path given to fs_write or an additional file grant. -/
def handle (s : Slot) : FileWrite.Object := ⟨[s.name],s.root⟩

def receive (i : Input) (bs : Bytes) (stage : Stage) : List Act :=
  let n := i.bump + bs.length
  match stage with
  | .size | .reserve => []
  | .set => [.growTo n]
  | .copy => [.growTo n,.bumpTo n]
  | .delivered => [.growTo n,.bumpTo n,.copyTo i.bump bs]

def read (i : Input) (v : Service) (c : Cell) : Result :=
  match c.published with
  | none => ⟨[.requestRead,.readEnd [] false],-404⟩
  | some bs =>
    match v.readFailure with
    | some n => ⟨[.requestRead,.readEnd (bs.take n) false],-404⟩
    | none =>
      let out := output i v.resource bs
      ⟨.requestRead :: .readEnd bs true :: receive i bs out.stage,out.value⟩

def ending (v : Service) (a : FileWrite.Answer) : Result :=
  if a.status ≠ .ok then ⟨[],-500⟩
  else if v.renameOK then ⟨[.rename,.publish],0⟩
  else if v.cleanupOK then ⟨[.rename,.cleanup,.cleaned],-500⟩
  else ⟨[.rename,.cleanup],-500⟩

def stage (s : Slot) (v : Service) (xs : Bytes) :=
  FileWrite.serve (handle s) xs v.turns

def put (s : Slot) (v : Service) (xs : Bytes) : Result :=
  if v.openOK then
    let a := stage s v xs
    let endOp := ending v a
    ⟨[.openTemp,.truncate] ++ a.events.map Act.handle ++ endOp.events,endOp.code⟩
  else ⟨[.openTemp],-500⟩

def delete (v : Service) (c : Cell) : Result :=
  if !v.deleteOK then ⟨[.remove],-500⟩
  else if c.published.isSome then ⟨[.remove,.deleted],0⟩
  else ⟨[.remove],-404⟩

def perform (i : Input) (s : Slot) (v : Service) (c : Cell) : Op → Result
  | .get => read i v c
  | .put xs => put s v xs
  | .delete => delete v c

end KeyValue
