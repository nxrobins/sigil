import ReadRuntime.Code
import ReadRuntime.Host

namespace ReadRuntime
open CsvRead

/-- Live values at block boundaries, omitting borrow-only temporaries.
    The Bool in an answer is the path-drop flag _76. The moved String
    needs no normal-path drop. No step is available on an invalid tag. -/
inductive Live where
  | start
  | text (x : Except Issue String)
  | resolved (x : Option Object)
  | path (o : Object)
  | decision (o : Object) (ok : Bool)
  | named (s : String)
  | denial (s : String) (v : Int)
  | denied
  | read (t : Transfer)
  | bytes (xs : Bytes)
  | sized (xs : Bytes) (n : Nat)
  | answer (v : Response) (dropPath : Bool)

inductive Step where
  | jump (pc : Nat) (values : Live) (actions : Journal := [])
  | halt (v : Response)
  | invalid
open Step

/-- The operands, try discriminants, path drop and output status are
    specialized to the register layout in render. No listing is executed
    unless its normal-path blocks match that layout. -/
def step (h : Host) (r : Request) (arg : Except Issue String) : Block → Live → Step
  | .copyPath k, .start => jump k (.text arg) [.model (.call r.input),.arguments]
  | .tryText k, .text x => jump k (.text x)
  | .testText yes _, .text (.ok s) => jump yes (.text (.ok s))
  | .testText _ no, .text (.error e) => jump no (.text (.error e))
  | .badPath k, .text (.error e) => jump k (.answer (.error e) false)
  | .canonicalize k, .text (.ok s) =>
    let found := h.lookup s
    jump k (.resolved found) [.model (.canonicalize s),.model (.resolved found)]
  | .mapLookup k, .resolved o | .tryLookup k, .resolved o => jump k (.resolved o)
  | .testLookup yes _, .resolved (some o) => jump yes (.resolved (some o))
  | .testLookup _ no, .resolved none => jump no (.resolved none)
  | .missing k, .resolved none => jump k (.answer (.error .unresolved) false)
  | .roots k, .resolved (some o) => jump k (.path o) [.grantSnapshot]
  | .borrowPath k, .path o => jump k (.path o)
  | .grant k, .path o =>
    let ok := r.roots.any fun root => root.isPrefixOf o.path
    jump k (.decision o ok) [.model (.check o.path ok)]
  | .testGrant no yes, .decision o ok => jump (if ok then yes else no) (.decision o ok)
  | .deniedArm k, .decision _ false => jump k .denied
  | .label k, .denied => jump k (.named "fs_read")
  | .errorCode k, .named name => jump k (.denial name (-403))
  | .logDeny k, .denial s v => jump k .denied [.diagnostic s v 0]
  | .deny k, .denied => jump k (.answer (.error .forbidden) true)
  | .readArm k, .decision o true => jump k (.path o)
  | .readFile k, .path o =>
    let t := h.fetch o.path
    jump k (.read t) [.model (.read o.path),.model (.received t)]
  | .mapRead k, .read t | .tryRead k, .read t => jump k (.read t)
  | .testRead yes _, .read (.complete a xs) => jump yes (.read (.complete a xs))
  | .testRead _ no, .read t => jump no (.read t)
  | .failedRead k, .read .unopened | .failedRead k, .read (.interrupted ..) =>
      jump k (.answer (.error .io) false)
  | .toVector k, .read (.complete _ xs) => jump k (.bytes xs)
  | .length k, .bytes xs => jump k (.sized xs xs.length) [.measure xs.length]
  | .testLength ok big, .sized xs n => jump (if n > fileLimit then big else ok) (.bytes xs)
  | .tooLarge k, .bytes _ => jump k (.answer (.error .tooLarge) false) [.releaseBytes]
  | .asSlice k, .bytes xs => jump k (.bytes xs)
  | .output k, .bytes xs =>
    let s := allocate h.arena r.bump xs.length
    jump k (.answer (s.response r.bump xs) false) (s.changes r.bump xs)
  | .dropVec k, .answer v false => jump k (.answer v false) [.releaseBytes]
  | .testDrop clear drop, .answer v d => jump (if d then drop else clear) (.answer v d)
  | .dropPath k, .answer v true => jump k (.answer v false) [.releasePath]
  | .lookupReturn k, .answer v false | .readReturn k, .answer v false
  | .finishOutput k, .answer v false | .clearPath k, .answer v false
  | .clearString k, .answer v false => jump k (.answer v false)
  | .done, .answer v false => halt v
  | _, _ => invalid

structure Run where
  visited : List Nat
  exit : Exit
  deriving DecidableEq, Repr

def walk (program : Code) (h : Host) (r : Request) (arg : Except Issue String) :
    Nat → Nat → Live → Journal → List Nat → Option Run
  | 0,_,_,_,_ => none
  | k+1,pc,locals,j,seen =>
    match program pc with
    | none => none
    | some op =>
      match step h r arg op locals with
      | invalid => none
      | halt v => some ⟨seen ++ [pc],emit j v⟩
      | jump next l actions => walk program h r arg k next l (j ++ actions) (seen ++ [pc])

def machine (h : Host) (r : Request) (m : Memory) (steps := 24) :=
  walk code h r (slice m h.arena.size 1024 r.input.length) steps 0 .start [.exports] []

end ReadRuntime
