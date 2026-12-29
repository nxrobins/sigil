import WriteShim.Graph
import WriteShim.Slices
import WriteShim.WriteAll
import ReadProvider.Roots

namespace WriteShim
open FileWrite

/-- Only ELOOP maps to 403. Other and absent errno map to 500.
    The Unix boundary supplies this classification. -/
inductive Attempt where
  | loop | other | absent | opened (actual : Object)
  deriving Repr, DecidableEq

def Attempt.view : Attempt → Opened
  | .loop => .noFollow
  | .other | .absent => .failed
  | .opened o => .createdOrTruncated o

structure Call where
  request : Request
  resolve : String → Lookup
  openAt : Path → Attempt
  turns : List Turn

def Call.world (c : Call) : World := ⟨c.resolve,fun p => (c.openAt p).view⟩

inductive Local where
  | exports | arguments | string | bytes | grants
  | new | writable | create | truncate | noFollow
  | joined | parent | buffer | name
  deriving Repr, DecidableEq

inductive Action where
  | model (item : Entry)
  | inside (step : Local)
  | exit (code : Int) (count : Nat)
  deriving Repr, DecidableEq

inductive Outcome where
  | early (fault : Fault)
  | rejected (fault : Fault)
  | transferred (status : Status) (size : Nat)
  deriving Repr, DecidableEq

def Outcome.code : Outcome → Int
  | .early f | .rejected f => f.code
  | .transferred k _ => k.code

def Outcome.reply : Outcome → Entry
  | .early f => .refused f false
  | .rejected f => .refused f true
  | .transferred k _ => .io (.reply k.code)

def Outcome.failed : Outcome → Bool
  | .transferred .ok _ => false
  | _ => true

inductive Reg where
  | start | memory (m : Bytes) | name (m : Bytes) (s : String) | body (s : String) (xs : Bytes)
  | lookup (answer : Lookup) (xs : Bytes) | target (o : Object) (xs : Bytes)
  | opened (o : Object) (xs : Bytes) | sent (o : Object) (result : Outcome)
  | result (answer : Outcome)
  deriving Repr, DecidableEq

structure Frame where
  reg : Reg
  log : List Action
  deriving Repr, DecidableEq

def Frame.note (s : Frame) (item : Action) : Frame := {s with log := s.log ++ [item]}
def Frame.atReg (s : Frame) (r : Reg) : Frame := {s with reg := r}

abbrev Move := Option (Bool × Frame)
def go (s : Frame) : Move := some (false,s)
def mark (s : Frame) (op : Local) : Move := go (s.note (.inside op))
def branch (s : Frame) (b : Bool) : Move := some (b,s)

def exports (g : Guest) : Reg :=
  match g.memory,g.bumpExport with
  | some m,true => .memory m
  | _,_ => .result (.early .exports)

def putName (m : Bytes) : Except Fault String → Reg
  | .ok s => .name m s
  | .error f => .result (.early f)

def putBody (s : String) : Except Fault Bytes → Reg
  | .ok xs => .body s xs
  | .error f => .result (.early f)

def opened (s : Frame) (xs : Bytes) : Attempt → Frame
  | .loop => s.atReg (.result (.rejected .noFollow))
  | .absent | .other => s.atReg (.result (.rejected .openIO))
  | .opened actual => (s.note (.model (.truncate actual))).atReg (.opened actual xs)

def transfer (s : Frame) (o : Object) (n : Nat) (t : Transfer) : Frame :=
  ⟨.sent o (.transferred t.status n),s.log ++ t.events.map (fun e => .model (.io e))⟩

/-- Register errors and unsupported path limits have no successor. -/
def step (c : Call) (op : Op) (s : Frame) : Move :=
  match op,s.reg with
  | .pass,_ => go s
  | .entry,.start => go (s.note (.model (.mediate .enter)))
  | .exports,.start => mark (s.atReg (exports c.request.guest)) .exports
  | .dispatch,.memory _ => mark s .arguments
  | .tried,.result (.early _) => branch s true
  | .tried,.memory _ | .tried,.name .. | .tried,.body .. => branch s false
  | .path 65536,.memory m => do
    let v ← checkedString m c.request.guest.path
    mark (s.atReg (putName m v)) .string
  | .body limit,.name m name => do
    let v ← bytes m limit c.request.guest.body
    mark (s.atReg (putBody name v)) .bytes
  | .parent,.body name _ => go (s.note (.model (.mediate (.parent name))))
  | .resolved,.body name xs => go (s.atReg (.lookup (c.resolve name) xs))
  | .parentOK,.lookup .unresolved _ =>
    branch ((s.note (.model (.mediate (.resolved .unresolved)))).atReg (.result (.early .unresolved))) true
  | .parentOK,.lookup .noName _ | .parentOK,.lookup (.found _) _ => branch s false
  | .leafOK,.lookup .noName _ =>
    branch ((s.note (.model (.mediate (.resolved .noName)))).atReg (.result (.early .noName))) true
  | .leafOK,.lookup (.found o) xs =>
    branch ((s.note (.model (.mediate (.resolved (.found o))))).atReg (.target o xs)) false
  | .grants,.target .. => mark s .grants
  | .allows,.target o _ =>
    let ok := (ReadProvider.first o.path c.request.writeRoots).isSome
    let next := s.note (.model (.mediate (.check o.path ok)))
    go (if ok then next else next.atReg (.result (.rejected .denied)))
  | .denied,.target .. => branch s true
  | .denied,.result (.rejected .denied) => branch s false
  | .new,.target .. => mark s .new
  | .writable,.target .. => mark s .writable
  | .create,.target .. => mark s .create
  | .truncate,.target .. => mark s .truncate
  | .noFollow,.target .. => mark s .noFollow
  | .openFile,.target o xs =>
    go (opened (s.note (.model (.mediate (.openUnix o.path)))) xs (c.openAt o.path))
  | .openOK,.result (.rejected _) => branch s true
  | .openOK,.opened .. => branch s false
  | .writeAll,.opened o xs => go (transfer s o xs.length (writeAll o xs c.turns))
  | .writeOK,.sent _ outcome => branch s outcome.failed
  | .dropFile,.sent o result => go ((s.note (.model (.io (.drop o)))).atReg (.result result))
  | .completed,.result result => branch s result.failed
  | .diagError,.result result => go (s.note (.exit result.code 0))
  | .diagOk,.result (.transferred .ok n) => go (s.note (.exit 0 n.toUInt32.toNat))
  | .dropJoined,.result _ => mark s .joined
  | .dropParent,.result _ => mark s .parent
  | .dropBytes,.result _ => mark s .buffer
  | .dropName,.result _ => mark s .name
  | .returned,.result result => go (s.note (.model result.reply))
  | _,_ => none

def execute (c : Call) (limit := 62) :=
  ReadHelpers.start graph (step c) ⟨.start,[]⟩ limit

end WriteShim
