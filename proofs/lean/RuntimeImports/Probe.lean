import RuntimeImports.Integration

namespace RuntimeImports.Probe

def request (j i : Nat) (n : Int32) : Request :=
  match i with
  | 0 => .debit n
  | 1 => .marker
  | 2 => .alloc n ⟨j != 0,j != 1,j != 3,j != 2⟩
  | 3 => .blocked .send
  | 4 => .blocked .ask
  | 5 => .blocked .spawn
  | 6 => .blocked .restrict
  | 7 => .blocked .split
  | _ => .blocked .mint

def call (j ptr i : Nat) (n : Int32) (fuel limit : Nat) : Call :=
  ⟨true,.entry,fuel,limit,⟨⟨ptr,65536⟩,fuel⟩,request j i n,false⟩

def returned : Reply → Int
  | .done ptr => Int.ofNat (ptr.getD 0)
  | _ => -1

def row (j ptr i : Nat) (n : Int32) (fuel limit : Nat) (r : Record) : List Int :=
  [↑j,↑ptr,↑i,n.toInt,↑fuel,↑limit,returned r.result,↑r.final.state.heap.bump,
    ↑r.final.state.heap.size,↑r.final.state.fuel,if r.final.exhausted then 1 else 0]

/-- There is at most one start action. For these guests, input placement
    reserves zero bytes at a valid mutable bump after any successful start. -/
def invoke (limit budget : Nat) (s : State) : List (Stage × Request) → List Int
  | [] => [0,↑(budget - s.fuel)]
  | (phase,q)::rest =>
    let e := step limit s q
    match reply phase budget s e with
    | .done _ => invoke limit budget (e.next s) rest
    | .outOfFuel paid => [1,↑paid]
    | .trap => [2,0]

def fixed (i : Nat) (n : Int32) (boot : Bool) (limit fuel : Nat) : List Int :=
  let x := request 4 i n
  let payment := (Stage.entry,Request.debit 1)
  let qs := if boot then [(.start,x),payment,payment] else [payment,(.entry,x),payment]
  [↑i,n.toInt,if boot then 1 else 0,↑limit,↑fuel] ++
    invoke limit fuel ⟨⟨1024,65536⟩,fuel⟩ qs

def shapes : List Listing.Shape :=
  [.paid,.negative,.exhausted,.marker,
   .blocked .send,.blocked .ask,.blocked .spawn,.blocked .restrict,.blocked .split,.blocked .mint,
   .alloc .negative,.alloc .memory,.alloc .global,.alloc .overflow,.alloc .budget,.alloc .growth,
   .alloc (.refused false),.alloc (.refused true),.alloc (.reserved false),.alloc (.reserved true)]

def change : Listing.Change → Int
  | .debit => 1
  | .flag => 2
  | .grown => 3
  | .publish => 4
  | .finish => 5

def cuts (other : Bool) (sh : Listing.Shape) : List (List Int) :=
  let path := Listing.schedule other sh
  (List.range (path.length+1)).map fun i =>
    let pcs := path.take i
    [Int.ofNat i] ++ (pcs.map (fun p => Int.ofNat (100*p.1+p.2))) ++ [-1] ++
      ((pcs.flatMap (Listing.changes sh)).map change)

end RuntimeImports.Probe
