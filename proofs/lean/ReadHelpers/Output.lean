import ReadHelpers.Bounds
import ReadRuntime.Host

namespace ReadHelpers.Output
open CsvRead ReadRuntime

inductive Op where
  | pass | failed | mapFault (code : Nat) | packResult | hasShim | traceExit
  | hostLength | write | getGlobal | asUnsigned | checked | widen | setGlobal
  | dataSize | fits | exceeds | reject | subtract | divCeil (unit : Nat) | grow
  deriving Repr, DecidableEq

/-- Guest::output with shim = None, write_to_guest, alloc_from_bump,
    ensure_guest_capacity. Calls push the MIR return edge. -/
def graph : Program Op := [
  [(.pass,.call 1 1),(.mapFault 500,.next 2),(.pass,.next 3),
   (.failed,.branch 5 6 (some 4)),(.pass,.impossible),(.packResult,.next 7),
   (.pass,.next 10),(.hasShim,.branch 9 8 (some 4)),(.traceExit,.next 9),
   (.pass,.next 10),(.pass,.ret)],
  [(.hostLength,.next 1),(.pass,.call 2 2),(.pass,.next 3),
   (.failed,.branch 5 6 (some 4)),(.pass,.impossible),(.write,.next 7),
   (.pass,.next 12),(.pass,.next 8),(.pass,.next 9),(.failed,.branch 10 11 (some 4)),
   (.pass,.next 12),(.pass,.next 12),(.pass,.ret)],
  [(.getGlobal,.next 1),(.pass,.next 2),(.asUnsigned,.next 3),(.checked,.next 4),
   (.pass,.next 5),(.pass,.next 6),(.failed,.branch 8 9 (some 7)),(.pass,.impossible),
   (.widen,.next 10),(.pass,.next 20),(.pass,.call 3 11),(.pass,.next 12),
   (.failed,.branch 13 14 (some 7)),(.setGlobal,.next 15),(.pass,.next 20),
   (.pass,.next 16),(.pass,.next 17),(.failed,.branch 18 19 (some 7)),
   (.pass,.next 20),(.pass,.next 20),(.pass,.ret)],
  [(.dataSize,.next 1),(.fits,.branch 3 2),(.pass,.next 17),(.pass,.next 4),
   (.pass,.next 5),(.exceeds,.branch 8 6),(.pass,.next 7),(.reject,.next 17),
   (.subtract,.next 9),(.divCeil 65536,.next 10),(.grow,.next 11),(.pass,.next 12),
   (.pass,.next 13),(.failed,.branch 15 16 (some 14)),(.pass,.impossible),
   (.pass,.next 17),(.pass,.next 17),(.pass,.ret)]]

structure Config where
  arena : Arena
  budget : Nat
  bump : Nat
  length : Nat

structure Effects where
  growth : Option (Nat × Bool)
  update : Option (Nat × Bool)
  transfer : Option (Nat × Nat × Bool)
  deriving DecidableEq, Repr

/-- Only values live between operations are retained. A failed attempt
    survives propagation through Result along with any committed effects. -/
inductive Value where
  | init
  | size (n : Nat)
  | loaded (p n : Nat)
  | ptr (p n : Nat)
  | endPos (p k : Nat)
  | measured (p k bytes : Nat)
  | growth (p k diff : Nat)
  | pages (p k count : Nat)
  | ready (p k : Nat) (change : Option (Nat × Bool))
  | reserved (p k : Nat) (change : Option (Nat × Bool))
  | written (p k : Nat) (change : Option (Nat × Bool))
  | error (effects : Effects)
  | reported (effects : Effects) (status : Nat)
  | packed (effects : Effects) (result : Int)
  deriving DecidableEq, Repr

def clean : Effects := ⟨none,none,none⟩

def step (c : Config) : Op → Value → Option (Bool × Value)
  | .pass, v => some (false,v)
  | .failed, v@(.error _) | .failed, v@(.reported ..) => some (true,v)
  | .failed, v => some (false,v)
  | .hostLength,.init => some (false,.size (c.length % word))
  | .getGlobal,.size n => some (false,.loaded c.bump n)
  | .asUnsigned,.loaded p n => some (false,.ptr (p % word) n)
  | .checked,.ptr p n =>
    some (false,if p+n < word then .endPos p (p+n) else .error clean)
  | .widen,v@(.endPos ..) => some (false,v)
  | .dataSize,.endPos p k => some (false,.measured p k c.arena.size)
  | .fits,.measured p k bytes =>
    some (decide (k ≤ bytes), if k ≤ bytes then .ready p k none else .measured p k bytes)
  | .exceeds,v@(.measured _ k _) => some (decide (k > c.budget),v)
  | .reject,.measured .. => some (false,.error clean)
  | .subtract,.measured p k bytes =>
    if bytes ≤ k then some (false,.growth p k (k-bytes)) else none
  | .divCeil unit,.growth p k d =>
    if unit == 0 then none else
      some (false,.pages p k (d / unit + if d % unit == 0 then 0 else 1))
  | .grow,.pages p k count =>
    let change := some (count,c.arena.growOK)
    some (false,if c.arena.growOK then .ready p k change else .error ⟨change,none,none⟩)
  | .setGlobal,.ready p k g =>
    some (false,if c.arena.setOK then .reserved p (k % word) g else .error ⟨g,some (k % word,false),none⟩)
  | .write,.reserved p k g =>
    some (false,if c.arena.copyOK then .written p k g else .error ⟨g,some (k,true),some (p,c.length,false)⟩)
  | .mapFault s,.error a => some (false,.reported a s)
  | .mapFault _,v@(.written ..) => some (false,v)
  | .packResult,.written p k g =>
    some (false,.packed ⟨g,some (k,true),some (p,c.length,true)⟩ (pack p (c.length % word)))
  | .hasShim,v@(.packed ..) => some (false,v)
  | _,_ => none

def execute (c : Config) (steps := 48) := start graph (step c) .init steps

end ReadHelpers.Output
