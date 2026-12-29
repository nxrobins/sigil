import RuntimeImports.Sequences

namespace RuntimeImports.Listing
open HttpExchange.Listing (Graph walk)

def code : List Graph :=
 [[[1],[2],[3],[4],[6,7,5],[],[10,8],[12],[9],[12],[11],[12],[13]],
  [[1]],
  [[1],[2],[3],[5,6,4],[],[7],[17],[8],[9],[10,11,4],[12],[17],[13],[14],[15,16,4],[17],[17],[18]],
  [[1],[2]],
  [[1],[2]],
  [[1],[2]],
  [[1],[2]],
  [[1],[2]],
  [[1],[2]],
  [[1],[2],[3],[4]],
  [[1],[3,2,17],[5],[4,2],[6],[13],[7],[9,8,17],[11],[10,8],[12],[13],[13],[18],[],[],[],[]],
  [[1],[2],[3],[4],[5],[6],[8,9,7],[],[10],[20],[11],[12],[13,14,7],[15],[20],[16],[17],[18,19,7],[20],[20],[21]],
  [[1],[3,2],[17],[4],[5],[8,6],[7],[17],[9],[10],[11],[12],[13],[15,16,14],[],[17],[17],[18]],
  [[1],[2],[3],[4],[5],[6]]]

inductive Exit where
  | negative | memory | global | overflow | budget | growth | refused (grew : Bool) | reserved (grew : Bool)
  deriving DecidableEq, Repr

def outcome : Route → Exit
  | .negative => .negative
  | .memory => .memory
  | .global => .global
  | .overflow => .overflow
  | .budget => .budget
  | .growth => .growth
  | .refused k => .refused (k != 0)
  | .reserved k => .reserved (k != 0)

inductive Shape where
  | paid | negative | exhausted | marker | blocked (b : Blocked) | alloc (x : Exit)
  deriving DecidableEq, Repr

def shape : Event → Shape
  | .paid _ => .paid
  | .negative => .negative
  | .exhausted => .exhausted
  | .marker => .marker
  | .unavailable b => .blocked b
  | .allocation r _ => .alloc (outcome r)

abbrev PC := Nat × Nat
def atFn (i : Nat) (xs : List Nat) : List PC := xs.map fun n => (i,n)

def blockedIndex : Blocked → Nat
  | .send => 3
  | .ask => 4
  | .spawn => 5
  | .restrict => 6
  | .split => 7
  | .mint => 8

def room : Exit → List Nat
  | .budget => [0,1,3,4,5,6,7,17,18]
  | .growth => [0,1,3,4,5,8,9,10,11,12,13,16,17,18]
  | .reserved true | .refused true => [0,1,3,4,5,8,9,10,11,12,13,15,17,18]
  | _ => [0,1,2,17,18]

def bump (x : Exit) : List PC :=
  atFn 11 [0,1,2,3,4,5,6] ++ match x with
  | .overflow => atFn 11 [9,20,21]
  | _ => atFn 11 [8,10] ++ atFn 12 (room x) ++
     atFn 11 (match x with
       | .refused _ => [11,12,13,15,16,17,19,20,21]
       | .reserved _ => [11,12,13,15,16,17,18,20,21]
       | _ => [11,12,14,20,21])

/-- On an export failure the observation records whether lookup returned
    an external value of the wrong kind. Both cases return the same error. -/
def exports (other : Bool) (x : Exit) :=
  atFn 10 (match x with
    | .memory => if other then [0,1,3,2,5,13,18] else [0,1,2,5,13,18]
    | .global => if other then [0,1,3,4,6,7,9,8,11,13,18] else [0,1,3,4,6,7,8,11,13,18]
    | _ => [0,1,3,4,6,7,9,10,12,13,18])

def allocate (other : Bool) (x : Exit) : List PC :=
  atFn 2 [0] ++ atFn 9 [0,1,2,3,4] ++ atFn 2 [1,2,3] ++ match x with
  | .negative => atFn 2 [6,17,18]
  | _ => atFn 2 [5] ++ exports other x ++ match x with
    | .memory | .global => atFn 2 [7,8,9,11,17,18]
    | _ => atFn 2 [7,8,9,10] ++ bump x ++
      atFn 2 [12,13,14,(match x with | .reserved _ => 15 | _ => 16),17,18]

def schedule (other : Bool) : Shape → List PC
  | .paid => atFn 0 (SolverHost.Listing.charge true)
  | .negative => atFn 0 [0,1,2,3,4,7,12,13]
  | .exhausted => atFn 0 (SolverHost.Listing.charge false)
  | .marker => atFn 1 [0,1]
  | .blocked b => atFn (blockedIndex b) [0] ++ atFn 13 [0,1,2,3,4,5,6] ++ atFn (blockedIndex b) [1,2]
  | .alloc x => allocate other x

def frame (i : Nat) (xs : List PC) :=
  xs.filterMap fun p => if p.1 = i then some p.2 else none

noncomputable def follows (gs : List Graph) (xs : List PC) : Bool :=
  xs.all (fun p => p.1 < gs.length) && (List.range gs.length).all fun i =>
    let g := gs[i]?.getD []
    let f := frame i xs
    f.isEmpty || (f.head? == some 0 && decide (walk g 0 f.tail g.length))

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem compiled (flag sh) : follows code (schedule flag sh) = true := by
  cases sh with
  | blocked b => cases b <;> cases flag <;> decide +kernel
  | alloc x => cases x <;> cases flag <;> first | decide +kernel | rename_i b; cases b <;> decide +kernel
  | _ => decide +revert +kernel

end RuntimeImports.Listing
