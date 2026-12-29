import SolverHost.Startup

namespace SolverHost.Probe
open CNF (Formula Literal wire Certificate Step)
def x : CNF.Atom := [false]
def y : CNF.Atom := [true]
def yes := Literal.mk x true
def no := Literal.mk x false
def other := Literal.mk y true
def neg := Literal.mk y false

def formula : Nat → Formula
  | 8 => [[yes]]
  | 9 => [[yes],[no]]
  | 10 => [[]]
  | 11 => [[yes,neg]]
  | _ => []

def data (j : Nat) : Bytes :=
  match j with
  | 5 => [255]
  | 6 => [97,0,98]
  | 7 => []
  | 8 | 9 | 10 | 11 | 15 => wire (formula j)
  | 12 => [206,169]
  | _ => [120]

def input (j g : Nat) : Call :=
  let xs := data j
  let mem := 93 :: xs ++ [15]
  let arg := match j with
    | 0 => (⟨-1,0⟩ : FileWrite.Slice)
    | 1 => ⟨-1,-1⟩
    | 2 => ⟨-1,1048577⟩
    | 3 => ⟨-1,1⟩
    | 4 => ⟨3,1⟩
    | 13 => ⟨2147483647,0⟩
    | 14 => ⟨1,1048576⟩
    | _ => ⟨1,Int32.ofNat xs.length⟩
  ⟨g,⟨mem,mem.length,decide (3 ≤ j)⟩,arg⟩

def observed : Nat → Observation
  | 0 => .empty
  | 1 => .unknown
  | 2 => .unsat
  | _ => .sat

/-- Observable adapter calls. Negative pointers never reach the memory adapter. -/
def tag : Event → Option Int
  | .authority _ => some 1
  | .deniedTrace "z3_check" (-403) 0 => some 2
  | .exports _ => some 3
  | .attemptRead a => if a.ptr.toInt < 0 then none else some 4
  | .new .config => some 5
  | .new .context => some 6
  | .new .solver => some 7
  | .new .params => some 8
  | .setLimit 1000000 => some 9
  | .install => some 10
  | .parse _ => some 11
  | .assertions _ => some 12
  | .check _ => some 13
  | .release .params => some 15
  | .release .solver => some 16
  | .release .context => some 17
  | .release .config => some 18
  | _ => none

def allOn : Filter := ⟨true,true⟩

def sample (p : Package) (j g m : Nat) : Option (List Int × Evidence) := do
  let c := input j g
  let o := observed m
  let e := expected c 136 allOn (route c o)
  let z ← verify p c 136 o allOn e
  let (v,left) ← invoke p.image c 136 o
  guard (v.value = z ∧ v.after = c.input ∧ left = e.remaining ∧ left = 135)
  match DirectoryHost.exposure v with
  | .error err => guard (z < 0 ∧ err = -z)
  | .ok xs => guard ((z = 1 ∧ xs = [93]) ∨ (z = 0 ∧ xs = []))
  let tape := e.actions.filterMap tag
  let bytes := e.actions.findSome? (fun | .parse xs => some xs | _ => none)
  return ([↑j,↑g,↑m,z,↑tape.length] ++ tape ++ (bytes.getD []).map (fun b => Int.ofNat b.toNat),e)

def certificates : List Certificate :=
  [.model [],.model [x],.model [y],.model [x,y],.contradiction [],
   .contradiction [⟨0,1,x⟩],.contradiction [⟨0,1,y⟩],.contradiction [⟨1,0,x⟩],
   .contradiction [⟨0,2,x⟩],.contradiction [⟨0,1,x⟩,⟨0,1,x⟩]]

def verdicts (p : Package) (j g m : Nat) (e : Evidence) : List Int :=
  certificates.map fun cert =>
    (certify p (input j g) 136 (observed m) allOn e (formula j) cert).getD (-1)

end SolverHost.Probe
