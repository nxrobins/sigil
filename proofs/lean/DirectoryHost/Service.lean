import DirectoryHost.Mediation

namespace DirectoryHost
open KeyValue (Input Resource Stage output)

inductive Event where
  | request (arg : FileWrite.Slice)
  | resolve (s : String)
  | check (p : Path) (base : Option Path)
  | traceExit (name : String) (code : Int) (bytes : Nat)
  | attempt (path : Path)
  | acquire (h : Handle)
  | entry (h : Handle) (name : Bytes)
  | terminal (h : Handle) (eof : Bool)
  | release (h : Handle)
  | join (data : Bytes)
  | transfer (stage : Stage)
  | reply (value : Int)
  deriving DecidableEq, Repr

structure View where
  after : Input
  value : Int
  deriving DecidableEq, Repr

def fail (i : Input) (e : Int) : View := ⟨i,e⟩

def result (i : Input) (r : Resource) : Route → View
  | .exports => fail i (-500)
  | .text e => fail i e
  | .missing _ | .allowed _ .failed => fail i (-404)
  | .denied .. => fail i (-403)
  | .allowed _ (.opened b) =>
    if b.eof then
      let out := output i r (render b.names)
      ⟨out.after,out.value⟩
    else fail i (-500)

def lead (q : Permit) : List Event :=
  [.resolve q.request,.check q.path (some q.base),.attempt q.path]

def collect (b : Batch) : List Event :=
  [.acquire b.handle] ++ b.names.map (.entry b.handle) ++
    [.terminal b.handle b.eof,.release b.handle]

def publish (i : Input) (r : Resource) (b : Batch) : List Event :=
  if b.eof then
    let data := render b.names
    [.join data] ++ (if data.length > FileWrite.bodyCap then []
      else [.transfer (output i r data).stage])
  else []

def effects (i : Input) (r : Resource) : Route → List Event
  | .exports | .text _ => []
  | .missing s => [.resolve s]
  | .denied s p => [.resolve s,.check p none,.traceExit "fs_list" (-403) 0]
  | .allowed q .failed => lead q
  | .allowed q (.opened b) => lead q ++ collect b ++ publish i r b

def pending (c : Call) (r : Resource) (d : Route) :=
  Event.request c.arg :: effects c.input r d

def history (c : Call) (r : Resource) (d : Route) :=
  pending c r d ++ [.reply (result c.input r d).value]

def entries (xs : List Event) := xs.filterMap fun
  | .entry h n => some (h,n)
  | _ => none

def observations : Route → List (Handle × Bytes)
  | .allowed _ (.opened b) => b.names.map (b.handle,·)
  | _ => []

theorem counted (c r d) : entries (history c r d) = observations d := by
  match d with
  | .allowed _ (.opened b) =>
    simp [history,pending,effects,lead,collect,publish,entries,observations,List.filterMap_map]
    (repeat' split) <;> simp [Function.comp_def]
  | .allowed _ .failed | .exports | .text _ | .denied .. | .missing _ => rfl

theorem before (c r d v) : Event.reply v ∉ pending c r d := by
  match d with
  | .allowed _ (.opened b) =>
    simp [pending,effects,lead,collect,publish]
  | .allowed _ .failed | .exports | .text _ | .denied .. | .missing _ =>
    simp [pending,effects,lead]

theorem no_early {c r d xs v} (cut : xs <+: pending c r d) : Event.reply v ∉ xs :=
  fun mem => before _ _ _ _ (cut.subset mem)

theorem diagnostic (c r d name code n) :
    Event.traceExit name code n ∈ history c r d ↔
      (∃ s p, d = .denied s p) ∧ name = "fs_list" ∧ code = -403 ∧ n = 0 := by
  match d with
  | .allowed _ (.opened b) =>
    simp [history,pending,effects,lead,collect,publish]
  | .allowed _ .failed | .exports | .text _ | .denied .. | .missing _ =>
    simp [history,pending,effects,lead]

end DirectoryHost
