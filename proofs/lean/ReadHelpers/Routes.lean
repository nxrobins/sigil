import ReadHelpers.Output

namespace ReadHelpers.Output
open CsvRead ReadRuntime

def enter : Trace := [(0,0),(1,0),(1,1)] ++ atFn 2 [0,1,2,3,4,5,6]
def room : Trace := enter ++ atFn 2 [8,10] ++ atFn 3 [0,1]
def budget : Trace := room ++ atFn 3 [3,4,5]
def increase : Trace := budget ++ atFn 3 [8,9,10]
def carry : Trace := atFn 1 [2,3,6,12] ++ atFn 0 [1,2,3,6,10]
def tooBig := enter ++ atFn 2 [9,20] ++ carry
def noRoom := budget ++ atFn 3 [6,7,17] ++ atFn 2 [11,12,14,20] ++ carry
def noGrow := increase ++ atFn 3 [11,12,13,16,17] ++ atFn 2 [11,12,14,20] ++ carry
def reserved (grew : Bool) := if grew then increase ++ atFn 3 [11,12,13,15,17]
  else room ++ atFn 3 [2,17]
def assign := atFn 2 [11,12,13,15,16,17]
def transfer := assign ++ atFn 2 [18,20] ++ atFn 1 [2,3,5,7,8,9]
def noSet (grew : Bool) := reserved grew ++ assign ++ atFn 2 [19,20] ++ carry
def noCopy (grew : Bool) := reserved grew ++ transfer ++ atFn 1 [11,12] ++ atFn 0 [1,2,3,6,10]
def delivered (grew : Bool) := reserved grew ++ transfer ++ atFn 1 [10,12] ++ atFn 0 [1,2,3,5,7,9,10]

def routes := [tooBig,noRoom,noGrow,noSet false,noSet true,noCopy false,noCopy true,
  delivered false,delivered true]

theorem lengths : routes.map List.length = [21,33,38,33,42,37,46,39,48] := by decide +kernel

def finish (c : Config) (g : Option (Nat × Bool)) : Done Value :=
  let k := c.bump + c.length
  if c.arena.setOK then
    let effects : Effects := ⟨g,some (k,true),some (c.bump,c.length,c.arena.copyOK)⟩
    if c.arena.copyOK then ⟨.packed effects (pack c.bump c.length),delivered g.isSome⟩
    else ⟨.reported effects 500,noCopy g.isSome⟩
  else ⟨.reported ⟨g,some (k,false),none⟩ 500,noSet g.isSome⟩

def normal (c : Config) : Done Value :=
  let k := c.bump + c.length
  if k ≥ word then ⟨.reported clean 500,tooBig⟩
  else if k ≤ c.arena.size then finish c none
  else if k > c.budget then ⟨.reported clean 500,noRoom⟩
  else
    let d := extra c.arena.size k
    if c.arena.growOK then finish c (some (d,true))
    else ⟨.reported ⟨some (d,false),none,none⟩ 500,noGrow⟩

theorem covered (c : Config) : (normal c).blocks ∈ routes := by
  simp only [normal,finish]
  repeat' split
  all_goals simp [routes]

end ReadHelpers.Output
