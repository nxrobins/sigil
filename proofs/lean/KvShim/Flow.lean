import KvShim.Graph

namespace KvShim
open KeyValue

/-- Quotient the supplied service and argument results by the distinctions
    that are tested by the outer blocks. No reply or block number is an input. -/
inductive Route where
  | missingExports (k : Kind) | badName (k : Kind) | badKey (k : Kind)
  | badValue | denied (k : Kind)
  | writeFailed | renameFailed | stored
  | readFailed | large | copyFailed | delivered
  | removeFailed | absent | deleted
  deriving Repr, DecidableEq

def Route.method : Route → Kind
  | .missingExports k | .badName k | .badKey k | .denied k => k
  | .badValue | .writeFailed | .renameFailed | .stored => .put
  | .readFailed | .large | .copyFailed | .delivered => .get
  | .removeFailed | .absent | .deleted => .delete

def index : Kind → Nat
  | .get => 0
  | .put => 1
  | .delete => 2

/-- The option discriminant (_19) survives moving its contents.
    The drop flags _103 and _104 are separate registers. The remaining
    bits carry _70 and the presence of the argument to Guest::output. -/
structure Flags where
  someValue : Bool := false
  valueLive : Bool := false
  pathLive : Bool := false
  del : Bool := false
  named : Bool := false
  deriving Repr, DecidableEq

def putFlag (v : Flags) : Tag → Flags
  | .empty => {v with someValue := false, valueLive := true}
  | .filled => {v with someValue := true, valueLive := true}
  | .takeValue => {v with valueLive := false}
  | .holdPath => {v with pathLive := true}
  | .remove | .read => {v with pathLive := false}
  | .notDel => {v with del := false}
  | .isDel => {v with del := true}
  | .named => {v with named := true}
  | _ => v

def test (r : Route) (v : Flags) : Test → Bool
  | .exports => r == .missingExports r.method
  | .badNs => r == .badName r.method
  | .badKey => r == .badKey r.method
  | .badValue => r == .badValue
  | .isPut => r.method == .put
  | .denied => r == .denied r.method
  | .someValue => v.someValue
  | .writeErr => r == .writeFailed
  | .renameErr => r == .renameFailed
  | .isDelete => r.method == .delete
  | .del => v.del
  | .deleteErr => r == .absent || r == .removeFailed
  | .readErr => r == .readFailed
  | .tooLong => r == .large
  | .pathLive => v.pathLive
  | .valueLive => v.valueLive
  | .missing => r == .absent
  | .outputErr => r == .copyFailed
  | .named => v.named

abbrev PC := Nat × Nat

structure Cursor where
  pc : PC
  stack : List PC := []
  flags : Flags := {}

structure Visit where
  pc : PC
  tag : Tag
  deriving Repr, DecidableEq

inductive Step where
  | stop (v : Visit)
  | more (v : Visit) (next : Cursor)
  | invalid

def step (g : Graph) (r : Route) (c : Cursor) : Step := Id.run do
  let (f,n) := c.pc
  let some (tag,edge) := g[f]?.bind (·[n]?) | return .invalid
  let here : Visit := ⟨c.pc,tag⟩
  let flags := putFlag c.flags tag
  let jump := fun pc => Step.more here ⟨(f,pc),c.stack,flags⟩
  let call := fun k resumeAt => Step.more here ⟨(k,0),(f,resumeAt)::c.stack,flags⟩
  return match edge with
    | .next pc => jump pc
    | .dispatch a b d => jump (match r.method with
      | .get => a | .put => b | .delete => d)
    | .branch t a b => jump (if test r flags t then b else a)
    | .call k pc => call k pc
    | .onError t k pc => if test r flags t then call k pc else jump pc
    | .ret => match c.stack with
      | [] => .stop here
      | pc::rest => .more here ⟨pc,rest,flags⟩
    | .impossible => .invalid

def drive (g : Graph) (r : Route) : Nat → Cursor → Option (List Visit)
  | 0,_ => none
  | n+1,c => match step g r c with
    | .invalid => none
    | .stop v => some [v]
    | .more v next => (drive g r n next).map (v :: ·)

def walk (g : Graph) (r : Route) (fuel : Nat) :=
  drive g r fuel {pc := (index r.method,0)}

theorem exact {g r n c xs} (ok : drive g r n c = some xs) (m) :
    drive g r m c = if xs.length ≤ m then some xs else none := by
  induction n generalizing c xs m with
  | zero => simp [drive] at ok
  | succ n ih =>
    rw [drive] at ok
    cases h : step g r c <;> rw [h] at ok
    · cases ok; cases m <;> simp [drive,h]
    · rename_i v next
      cases call : drive g r n next <;> simp only [call] at ok
      · cases ok
      cases ok
      cases m with
      | zero => simp [drive]
      | succ fuel => simp only [drive,h,ih call fuel,List.length_cons,Nat.succ_le_succ_iff]
                     split <;> rfl
    · cases ok

end KvShim
