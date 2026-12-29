import KeyValue.Image

namespace KvShim
open KeyValue

/-- These are normal MIR edges. The last arm of an exhaustive enum switch
    is unreachable. A callback on an error is a call with a continuation. -/
inductive Test where
  | exports | badNs | badKey | badValue | isPut | denied | someValue
  | writeErr | renameErr | isDelete | del | deleteErr | readErr | tooLong
  | pathLive | valueLive | missing | outputErr | named
  deriving Repr, DecidableEq

inductive Edge where
  | next (n : Nat)
  | dispatch (get put delete : Nat)
  | branch (test : Test) (ifFalse ifTrue : Nat)
  | call (fn resumeAt : Nat)
  | onError (test : Test) (fn resumeAt : Nat)
  | ret | impossible
  deriving Repr, DecidableEq

inductive Tag where
  | pass | getArgs | putArgs | deleteArgs | delName | getName | putName
  | entry | exports | signed | shimDone | returned
  | namespaceArg | keyArg | valueArg | empty | filled | copyError
  | readGrant | writeGrant | keyPath | holdPath | takeValue | temporary
  | stage | rename | cleanup | ignore | notDel | isDel | remove | kind
  | read | size | named | output | packed | dropPath | dropOption
  | err403 | err404 | err413 | err500 | zero
  | denyExit | putExit | deleteExit | getExit
  deriving Repr, DecidableEq

abbrev Graph := List (List (Tag × Edge))

/-- Slots 0–2 are the linker closures, followed by Guest::kv,
    Guest::run, the body, four error callbacks, Guest::output and its
    callback. Keep original numbering including unreachable slots. -/
def graph : Graph :=
  [
  [(.getArgs,.call 3 1),(.returned,.ret)],
  [(.putArgs,.call 3 1),(.returned,.ret)],
  [(.deleteArgs,.call 3 1),(.returned,.ret)],
  [(.pass,.dispatch 4 3 2),(.pass,.impossible),(.delName,.next 5),(.putName,.next 5),
   (.getName,.next 5),(.entry,.next 6),(.pass,.call 4 7),(.shimDone,.ret)],
  [(.exports,.next 1),(.pass,.branch .exports 2 3),(.pass,.next 5),(.pass,.next 4),
   (.err500,.next 7),(.pass,.call 5 6),(.signed,.next 13),(.pass,.next 8),
   (.pass,.ret),(.pass,.impossible),(.pass,.impossible),(.pass,.impossible),
   (.pass,.impossible),(.pass,.next 8)],
  [(.namespaceArg,.next 1),(.pass,.next 2),(.pass,.branch .badNs 4 5),(.pass,.impossible),
   (.keyArg,.next 6),(.copyError,.next 79),(.pass,.next 7),(.pass,.branch .badKey 8 9),
   (.pass,.branch .isPut 10 11),(.copyError,.next 98),(.empty,.next 16),(.valueArg,.next 12),
   (.pass,.next 13),(.pass,.branch .badValue 14 15),(.filled,.next 16),(.copyError,.next 99),
   (.pass,.dispatch 18 17 17),(.pass,.next 21),(.pass,.next 19),(.pass,.next 20),
   (.readGrant,.next 100),(.pass,.next 22),(.writeGrant,.next 101),(.pass,.onError .denied 6 24),
   (.pass,.next 25),(.pass,.branch .denied 26 27),(.pass,.next 28),(.pass,.next 102),
   (.keyPath,.next 29),(.holdPath,.branch .someValue 49 30),(.takeValue,.next 31),(.temporary,.next 32),
   (.stage,.next 33),(.pass,.onError .writeErr 7 34),(.pass,.next 35),(.pass,.branch .writeErr 36 37),
   (.rename,.next 38),(.pass,.next 103),(.pass,.next 39),(.pass,.branch .renameErr 44 40),
   (.pass,.next 41),(.cleanup,.next 42),(.ignore,.next 43),(.err500,.next 73),
   (.pass,.next 45),(.pass,.next 46),(.putExit,.next 47),(.zero,.next 48),
   (.pass,.next 88),(.pass,.branch .isDelete 50 51),(.notDel,.next 52),(.isDel,.next 52),
   (.pass,.branch .del 60 53),(.remove,.next 54),(.pass,.onError .deleteErr 8 55),(.pass,.next 56),
   (.pass,.branch .deleteErr 57 58),(.deleteExit,.next 59),(.pass,.next 104),(.zero,.next 88),
   (.read,.next 61),(.pass,.onError .readErr 9 62),(.pass,.next 63),(.pass,.branch .readErr 64 65),
   (.size,.next 66),(.pass,.next 105),(.pass,.branch .tooLong 68 67),(.err413,.next 90),
   (.pass,.next 69),(.named,.call 10 70),(.pass,.next 88),(.pass,.next 72),
   (.pass,.next 79),(.pass,.next 74),(.pass,.next 90),(.pass,.next 76),
   (.pass,.branch .someValue 77 91),(.pass,.next 78),(.pass,.next 79),(.pass,.ret),
   (.pass,.impossible),(.pass,.impossible),(.pass,.impossible),(.pass,.impossible),
   (.pass,.impossible),(.pass,.impossible),(.pass,.impossible),(.dropPath,.next 71),
   (.pass,.branch .pathLive 71 87),(.dropPath,.next 75),(.pass,.branch .pathLive 75 89),(.pass,.branch .valueLive 77 92),
   (.dropOption,.next 77),(.pass,.impossible),(.pass,.impossible),(.pass,.impossible),
   (.pass,.impossible),(.pass,.impossible),(.pass,.next 78),(.pass,.next 77),
   (.pass,.next 23),(.pass,.next 23),(.pass,.next 76),(.pass,.next 73),
   (.pass,.next 90),(.pass,.next 90)],
  [(.pass,.next 1),(.denyExit,.next 2),(.err403,.ret)],
  [(.err500,.next 1),(.pass,.ret)],
  [(.kind,.next 1),(.pass,.next 2),(.pass,.branch .missing 4 3),(.err404,.next 5),
   (.err500,.next 5),(.pass,.next 6),(.pass,.ret),(.pass,.impossible),
   (.pass,.impossible)],
  [(.err404,.next 1),(.pass,.ret)],
  [(.output,.next 1),(.pass,.onError .outputErr 11 2),(.pass,.next 3),(.pass,.branch .outputErr 5 6),
   (.pass,.impossible),(.packed,.next 7),(.pass,.next 10),(.pass,.branch .named 9 8),
   (.getExit,.next 9),(.pass,.next 10),(.pass,.ret)],
  [(.err500,.next 1),(.pass,.ret)]]

theorem layout : graph.map List.length = [2,2,2,8,14,106,3,2,9,2,11,2] ∧
    (graph.flatten.filter (·.2 != .impossible)).length = 142 := by decide +kernel

end KvShim
