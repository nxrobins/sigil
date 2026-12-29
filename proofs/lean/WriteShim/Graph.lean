import ReadHelpers.Flow

namespace WriteShim
open ReadHelpers

/-- One typed instruction per reviewed normal block. Pass-through
    blocks include conversions with no additional shared effect.
    Cleanup slots remain impossible so the rustc numbers are preserved. -/
inductive Op where
  | pass | entry | exports | dispatch | returned
  | path (limit : Nat) | tried | body (limit : Nat) | parent | resolved
  | parentOK | leafOK | grants | allows | denied | diagError | diagOk
  | new | writable | create | truncate | noFollow | openFile | openOK
  | writeAll | writeOK | dropFile | completed
  | dropJoined | dropParent | dropBytes | dropName
  deriving Repr, DecidableEq

def dispatch : List (Op × Edge) :=
  [(.entry,.next 1),(.pass,.call 1 2),(.returned,.ret)]

def guest : List (Op × Edge) :=
  [(.exports,.next 1),(.tried,.branch 2 3 (some 12)),(.pass,.next 5),
   (.pass,.next 4),(.pass,.next 7),(.pass,.call 2 6),(.pass,.next 13),
   (.pass,.next 8),(.pass,.ret),(.pass,.impossible),(.pass,.impossible),
   (.pass,.impossible),(.pass,.impossible),(.pass,.next 8)]

def arguments : List (Op × Edge) := [(.dispatch,.call 3 1),(.pass,.ret)]

def path : List (Op × Edge) :=
  [(.path 65536,.next 1),(.pass,.next 2),(.tried,.branch 4 5 (some 3)),(.pass,.impossible),
   (.body 5242880,.next 6),(.pass,.next 47),(.pass,.next 7),(.tried,.branch 8 9 (some 3)),
   (.pass,.next 10),(.pass,.next 53),(.parent,.next 11),(.resolved,.next 12),
   (.pass,.next 13),(.pass,.next 14),(.parentOK,.branch 15 16 (some 3)),(.pass,.next 17),
   (.pass,.next 54),(.pass,.next 18),(.pass,.next 19),(.pass,.next 20),
   (.leafOK,.branch 21 22 (some 3)),(.pass,.next 23),(.pass,.next 55),(.grants,.next 24),
   (.pass,.next 25),(.allows,.next 26),(.denied,.branch 28 27),(.pass,.next 31),
   (.pass,.next 29),(.diagError,.next 30),(.dropJoined,.next 44),(.pass,.next 32),
   (.pass,.call 4 33),(.completed,.branch 35 34 (some 3)),(.pass,.next 38),(.pass,.next 36),
   (.diagOk,.next 37),(.pass,.next 40),(.diagError,.next 39),(.pass,.next 40),
   (.dropJoined,.next 41),(.dropParent,.next 42),(.dropBytes,.next 43),(.dropName,.next 47),
   (.dropParent,.next 45),(.dropBytes,.next 46),(.dropName,.next 47),(.pass,.ret),
   (.pass,.impossible),(.pass,.impossible),(.pass,.impossible),(.pass,.impossible),
   (.pass,.impossible),(.pass,.next 46),(.pass,.next 45),(.pass,.next 44)]

def unix : List (Op × Edge) :=
  [(.new,.next 1),(.writable,.next 2),(.create,.next 3),(.truncate,.next 4),
   (.noFollow,.next 5),(.openFile,.next 6),(.pass,.next 7),(.pass,.next 8),
   (.openOK,.branch 10 11 (some 9)),(.pass,.impossible),(.writeAll,.next 12),
   (.pass,.next 18),(.pass,.next 13),(.pass,.next 14),(.writeOK,.branch 15 16 (some 9)),
   (.dropFile,.next 18),(.pass,.next 17),(.dropFile,.next 18),(.pass,.ret),
   (.pass,.impossible),(.pass,.impossible)]

def graph : Program Op := [dispatch,guest,arguments,path,unix]

theorem layout : graph.map List.length = [3,14,2,56,21] ∧
    (graph.flatten.filter (·.2 != .impossible)).length = 83 := by decide +kernel

end WriteShim
