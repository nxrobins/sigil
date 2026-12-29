import HostSources.Contract

namespace SourceShim

inductive Test where
  | preferred | allowed | duration | low | high | failed | exports | outputErr | named
  deriving Repr, DecidableEq

inductive Edge where
  | next (n : Nat)
  | branch (test : Test) (ifFalse ifTrue : Nat)
  | call (fn resumeAt : Nat)
  | whenTrue (test : Test) (fn resumeAt : Nat)
  | ret | impossible
  deriving Repr, DecidableEq

inductive Tag where
  | pass | frozen | wallGrant | yes | no | entry | deny | exitSite | returned
  | sample | useFrozen | elapsed | millis | narrow | defaultZero
  | state | secureGrant | low | high | allocate | bad | expect | fill
  | request | response | fail | release | exports | err500 | signed | named | output | packed
  deriving Repr, DecidableEq

abbrev Graph := List (List (Tag × Edge))

/-- Linker clock, its duration callback, linker draw, Guest.run,
    draw callback, Guest.output and its error callback. Retain original
    numbering including cleanup and impossible discriminants. -/
def graph : Graph :=
  [
  [(.pass,.next 1),(.frozen,.next 2),(.pass,.next 3),(.wallGrant,.next 4),
   (.pass,.next 5),(.pass,.branch .preferred 7 6),(.pass,.next 8),(.pass,.next 8),
   (.pass,.branch .allowed 10 9),(.yes,.next 11),(.no,.next 11),(.entry,.next 12),
   (.pass,.branch .allowed 13 16),(.deny,.next 14),(.exitSite,.next 15),(.pass,.next 25),
   (.pass,.branch .preferred 18 19),(.pass,.impossible),(.sample,.next 20),(.useFrozen,.next 23),
   (.elapsed,.next 21),(.pass,.whenTrue .duration 1 22),(.defaultZero,.next 23),(.exitSite,.next 24),
   (.pass,.next 25),(.returned,.ret)],
  [(.millis,.next 1),(.narrow,.ret)],
  [(.pass,.next 1),(.state,.next 2),(.pass,.next 3),(.secureGrant,.next 4),
   (.pass,.branch .preferred 6 5),(.pass,.next 7),(.pass,.next 7),(.pass,.branch .allowed 9 8),
   (.yes,.next 10),(.no,.next 10),(.entry,.next 11),(.pass,.branch .allowed 12 13),
   (.deny,.next 31),(.low,.branch .low 14 16),(.high,.branch .high 15 16),(.allocate,.next 17),
   (.bad,.next 31),(.pass,.branch .preferred 23 18),(.pass,.next 19),(.pass,.next 20),
   (.expect,.next 21),(.pass,.next 22),(.fill,.next 34),(.pass,.next 24),
   (.request,.next 25),(.response,.next 26),(.pass,.branch .failed 28 27),(.fail,.next 30),
   (.pass,.call 3 29),(.release,.next 31),(.release,.next 31),(.returned,.ret),
   (.pass,.impossible),(.pass,.impossible),(.pass,.next 28)],
  [(.exports,.next 1),(.pass,.branch .exports 2 3),(.pass,.next 5),(.pass,.next 4),
   (.err500,.next 7),(.pass,.call 4 6),(.signed,.next 13),(.pass,.next 8),
   (.pass,.ret),(.pass,.impossible),(.pass,.impossible),(.pass,.impossible),
   (.pass,.impossible),(.pass,.next 8)],
  [(.pass,.next 1),(.named,.call 5 2),(.pass,.ret)],
  [(.output,.next 1),(.pass,.whenTrue .outputErr 6 2),(.pass,.next 3),(.pass,.branch .outputErr 5 6),
   (.pass,.impossible),(.packed,.next 7),(.pass,.next 10),(.pass,.branch .named 9 8),
   (.exitSite,.next 9),(.pass,.next 10),(.pass,.ret)],
  [(.err500,.next 1),(.pass,.ret)]]

end SourceShim
