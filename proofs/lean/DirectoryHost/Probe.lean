import DirectoryHost.Progress

namespace DirectoryHost.Probe
open KeyValue (Resource)

def names : Nat → List Bytes
  | 10 => [[122],[255],[10]]
  | 11 => []
  | 12 => [[122],[97],[115,117,98]]
  | 13 => [[90],[97],[65],[46,97]]
  | 14 => [[255],[254],[239,191,189]]
  | 15 => [[241,144,128,128],[128],[240,144,128,128]]
  | 16 => [[97,10,98]]
  | 17 => [[97],[98]]
  | 18 => [[10],[122,10],[10,97]]
  | 19 => [[195,169],[101,204,129]]
  | 20 => [[192,128],[193],[194,127],[194,128],[223,191]]
  | 21 => [[224,159,128],[224,160,128],[237,160,128],[237,159,191]]
  | 22 => [[240,143,191,191],[240,144,128,128],[244,143,191,191],[244,144,128,128],[245,140,128,128]]
  | 23 => [[241,128,65],[242,128,128,65],[237,128],[230],[241,128,128]]
  | 24 => [[46,104],[32],[9],[13,10],[92],[127]]
  | 25 => [[34],[239,187,191],[226,128,168],[97,13]]
  | 26 => [[100],[100],[100]]
  | 27 => [[97,97],[97],[97,97,97],[98]]
  | 28 => [[224,160,10],[244,143,191],[127,128],[195,169,255]]
  | 29 => [[254],[224,160,10],[241,128,128,65],[10,10],[194,128],[46,104],[239,191,189]]
  | _ => []

def base : Bytes := [98,97,115,101]
def path : Path := [base,[100]]
def table : ReadProvider.Tree
  | (0,[98,97,115,101]) => some 1
  | (1,[100]) => some 2
  | _ => none

def world (k : Nat) : World :=
  let extra := if k = 7 then [[base,[100,101,101,112,101,114]],[[111,116,104,101,114]]] else [[base],path]
  ⟨fun s => if k = 6 || s != "q" then none else some (ReadProvider.absolute path),
   [[98,97,115]] :: extra,0,table,[⟨(1,[122]),some 3⟩]⟩

def input (k : Nat) : Call :=
  let arg := match k with
    | 1 => (⟨-1,65537⟩ : FileWrite.Slice)
    | 2 => ⟨0,-1⟩
    | 3 => ⟨0,65537⟩
    | 4 => ⟨1,1⟩
    | _ => ⟨0,1⟩
  ⟨⟨[if k = 5 then 255 else 113],1,k != 0⟩,arg⟩

def resource (m : Nat) : Resource :=
  {canBump := m != 1,canCopy := m != 2,canGrow := m != 3}

def attempt (k : Nat) :=
  if k = 8 then Attempt.failed else .opened ⟨⟨2,19⟩,names k,k > 10⟩

def counts (events : List Event) (p : Event → Bool) : Int := (events.filter p).length

def describe (k m : Nat) (v : View) (events : List Event) : List Int :=
  let count := counts events
  let copies := count (fun | .transfer _ => true | _ => false)
  let data := if copies = 1 then events.findSome? (fun | .join bs => some bs | _ => none)
              else none
  let bs := data.getD []
  [↑k,↑m,v.value,count (fun | .resolve _ => true | _ => false),
   count (fun | .attempt _ => true | _ => false),↑(entries events).length,
   count (fun | .terminal _ true => true | _ => false),
   count (fun | .terminal _ false => true | _ => false),
   count (fun | .release _ => true | _ => false),
   count (fun | .traceExit "fs_list" (-403) 0 => true | _ => false),
   copies,↑bs.length] ++ bs.map (fun b => Int.ofNat b.toNat)

def sample (pkg : Package) (k m : Nat) : Option (List Int × Evidence) := do
  let c := input k
  let w := world k
  let r := resource m
  let a := attempt k
  let d ← run w c a
  let e := expected c r d
  let (got,v) ← verify pkg w c a r e
  guard (d = got)
  let answer ← invoke pkg.image w c.input c.arg.ptr c.arg.len a r
  guard (answer = v)
  match exposure v with
  | .error er => guard (v.value < 0 ∧ er = -v.value)
  | .ok data => guard (0 ≤ v.value ∧ data = render (names k))
  return (describe k m v e.events,e)

end DirectoryHost.Probe
