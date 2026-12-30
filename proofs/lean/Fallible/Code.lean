import Fallible.Typed

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive Level where
  | a0 | a1 | a2
  deriving DecidableEq

inductive Target where
  | identity | digit | pair
  deriving DecidableEq

def Target.index (o : Order) (t : Target) : Nat :=
  match o,t with
  | .libraryFirst,.identity => 1
  | .libraryFirst,.digit => 2
  | .libraryFirst,.pair => 3
  | .toolFirst,.identity => 3
  | .toolFirst,.digit => 0
  | .toolFirst,.pair => 1

def Target.site : Target → Site
  | .identity => .identity
  | .digit => .digit
  | .pair => .pair

inductive Bin where
  | add | mul | sub | lt | gt | eq

def Bin.code : Bin → Nat
  | .add => 2
  | .mul => 3
  | .sub => 4
  | .lt => 5
  | .gt => 6
  | .eq => 7

-- Record construction, paired field stores and paid calls are atomic at
-- this boundary. The three encodings differ in which charges are explicit.
inductive Op where
  | lit (d n : Nat)
  | bit (d : Nat) (v : Bool)
  | bin (b : Bin) (d x y : Nat)
  | wrap (d t v : Nat)
  | call (d : Nat) (t : Target) (args : List Nat)
  | propagate (d src : Nat)
  | read (d ptr : Nat)
  | alloc (d n : Nat)
  | write (ptr v : Nat)
  | tag (d src : Nat)
  | field (d src : Nat)

abbrev Words := List Nat

def Op.encode (o : Order) (l : Level) : Op → List Words
  | .lit d n => [[0,d,n]]
  | .bit d v => [[1,d,v.toNat]]
  | .bin b d x y => [[b.code,d,x,y]]
  | .wrap d t v => if l = .a0 then [[8,d,t,v]] else
      [[14,1],[15,d,12,8],[16,d,0,t,1],[16,d,4,v,0]]
  | .call d t args =>
      (if l = .a2 then [[14,1]] else []) ++ [[9,d,t.index o,args.length] ++ args]
  | .propagate d s => [[10,d,s]]
  | .read d p => [[11,d,p]]
  | .alloc d n => [[12,d,n]]
  | .write p v => [[13,p,v]]
  | .tag d s => [[17,d,s,0,3]]
  | .field d s => [[17,d,s,4,0]]

inductive End where
  | empty
  | ret (src : Nat)
  | jump (id : Nat)
  | dispatch (start exit : Nat)
  | branch (test yes no : Nat) (merge : Option Nat := none)

def End.words : End → Words
  | .empty => [20]
  | .ret s => [21,s]
  | .jump i => [22,i]
  | .dispatch a z => [23,a,z]
  | .branch c y n m => [24,c,y,n,(m.map (·+1)).getD 0]

structure Block where
  label : Nat
  ops : List Op
  last : End

def Block.words (o : Order) (l : Level) (b : Block) : Words :=
  let ops := b.ops.flatMap (Op.encode o l)
  [b.label,ops.length] ++ ops.flatten ++ b.last.words

structure Function where
  role : Nat
  arity : Nat
  ret : Nat
  slots : Words
  blocks : List Block

def Function.words (o : Order) (l : Level) (f : Function) : Words :=
  [f.role,f.arity,f.ret,f.slots.length] ++ f.slots ++ [f.blocks.length] ++
    f.blocks.flatMap (Block.words o l)

def initFn : Function := ⟨0,0,4,[],[⟨0,[],.empty⟩]⟩
def copyFn : Function := ⟨1,1,0,[0],[⟨0,[],.ret wordId.localId⟩]⟩

def digitFn : Function :=
  ⟨2,1,2,[0,1,0,2,0,1,1,0,2,0,1,2,0,0,1],[
    ⟨0,[.lit 2 48,.bin .lt 1 0 2],.branch 1 1 2⟩,
    ⟨1,[.lit 4 1,.bit 5 false,.wrap 3 5 4],.ret 3⟩,
    ⟨2,[.lit 7 57,.bin .gt 6 0 7],.branch 6 3 4⟩,
    ⟨3,[.lit 9 2,.bit 10 false,.wrap 8 10 9],.ret 8⟩,
    ⟨4,[.lit 13 48,.bin .sub 12 0 13,.bit 14 true,.wrap 11 14 12],.ret 11⟩]⟩

def pairFn : Function :=
  ⟨3,2,2,[0,0,0,2,0,2,2,0,0,0,0,1],[
    ⟨0,[.call 3 .digit [0],.propagate 2 3,.call 5 .digit [1],.propagate 4 5,
        .call 9 .identity [2],.lit 10 10,.bin .mul 8 9 10,.bin .add 7 8 4,
        .bit 11 true,.wrap 6 11 7],.ret 6⟩]⟩

structure Tests where
  yes : Nat
  no : Nat
  deriving DecidableEq

def emitted : Tests := ⟨0,1⟩
def shadow : Tests := ⟨1,0⟩

def Tests.layout (t : Tests) : Layout := ⟨1,0,0,t.yes,t.no⟩

def entryFn (t : Tests) : Function :=
  ⟨4,2,0,[0,0,1,0,0,0,2,0,0,0,0,0,3,3,1,0,0,4,0,0,0,0,0,3,3,1,0,0],[
    ⟨0,[.lit 3 2,.bin .lt 2 1 3],.branch 2 1 2⟩,
    ⟨1,[.lit 5 4294967296,.bin .mul 4 0 5],.ret 4⟩,
    ⟨2,[.read 7 0,.lit 10 1,.bin .add 9 0 10,.read 8 9,.call 6 .pair [7,8]],.dispatch 4 3⟩,
    ⟨4,[.tag 12 6,.lit 13 t.yes,.bin .eq 14 12 13],.branch 14 5 6 (some 6)⟩,
    ⟨5,[.field 11 6],.jump 7⟩,
    ⟨7,[.lit 16 1,.alloc 15 16,.write 15 11,.lit 20 4294967296,.bin .mul 19 15 20,
        .lit 21 1,.bin .add 18 19 21],.ret 18⟩,
    ⟨6,[.tag 23 6,.lit 24 t.no,.bin .eq 25 23 24],.branch 25 8 9 (some 9)⟩,
    ⟨8,[.field 22 6],.jump 10⟩,
    ⟨10,[.lit 27 4294967296,.bin .mul 26 0 27],.ret 26⟩,
    ⟨9,[],.jump 3⟩,
    ⟨3,[],.empty⟩]⟩

def table (o : Order) (t : Tests) : List Function :=
  match o with
  | .libraryFirst => [initFn,copyFn,digitFn,pairFn,entryFn t]
  | .toolFirst => [digitFn,pairFn,entryFn t,copyFn,initFn]

def airWords (o l t) := 200 :: (table o t).flatMap (Function.words o l)

def body : Target → Function
  | .identity => copyFn
  | .digit => digitFn
  | .pair => pairFn

theorem resolution (o t i) : (table o t)[Target.index o i]? = some (body i) := by
  cases o <;> cases i <;> rfl

theorem distinct_targets (o : Order) (i j : Target)
    (h : i.index o = j.index o) : i = j := by
  cases o <;> cases i <;> cases j <;> first | rfl | contradiction

end Fallible
