import Functional.Wasm.Module
import ResultLowering.Audit

namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A closed vocabulary. Load alignment hints distinguish the two projections.
inductive Atom where
  | get (n : Nat) | set (n : Nat)
  | i32 (n : Nat) | i64 (n : Nat)
  | add | sub | mul | lt | gt | eq32 | eqz | wrap | extend
  | read | tag | field (aligned : Bool) | putTag | putField | write
  | call (n : Nat) | ret | exitBlock | dead
  deriving DecidableEq

inductive Script where
  | done
  | step (i : Atom) (next : Script)
  | block (body next : Script)
  | branch (yes no next : Script)
  | whenTrue (yes next : Script)
  deriving DecidableEq

structure Fn where
  locals : List Kind
  code : Script
  deriving DecidableEq

inductive Role where
  | init | identity | digit | pair | entry
  deriving DecidableEq

open Functional.Wasm.Kind

def roles : Order → List Role
  | .libraryFirst => [.init,.identity,.digit,.pair,.entry]
  | .toolFirst => [.digit,.pair,.entry,.identity,.init]

def Role.sig : Role → Signature
  | .init => ⟨[],[]⟩
  | .identity => ⟨[i64],[i64]⟩
  | .digit => ⟨[i64],[i32]⟩
  | .pair => ⟨[i64,i64],[i32]⟩
  | .entry => Functional.Wasm.entryType

def atIndex (o : Order) (t : Target) := 8 + t.index o

def seq (ops : List Atom) (k : Script := .done) : Script := ops.foldr Script.step k

def record (dst tag value : Nat) := seq
  [.i32 1,.call 0,.i32 12,.call 4,.set dst,.get dst,.get tag,.putTag,
   .get dst,.get value,.putField,.get dst,.ret]

def digitHi := seq [.i64 57,.set 7,.get 0,.get 7,.gt,.set 6,.get 6]
  (.branch
    (seq [.i64 2,.set 9,.i32 0,.set 10] (record 8 10 9))
    (seq [.i64 48,.set 13,.get 0,.get 13,.sub,.set 12,.i32 1,.set 14] (record 11 14 12))
    (seq [.dead]))

def parseDigit := seq [.i64 48,.set 2,.get 0,.get 2,.lt,.set 1,.get 1]
  (.branch (seq [.i64 1,.set 4,.i32 0,.set 5] (record 3 5 4)) digitHi (seq [.dead]))

def combine (o) := seq
  [.i32 1,.call 0,.get 2,.call (atIndex o .identity),.set 9,.i64 10,.set 10,
   .get 9,.get 10,.mul,.set 8,.get 8,.get 4,.add,.set 7,.i32 1,.set 11] (record 6 11 7)

def propagate (o src ptr value k) := seq
  [.i32 1,.call 0,.get src,.call (atIndex o .digit),.set ptr,.get ptr,.tag,.eqz]
  (.whenTrue (seq [.get ptr,.ret]) (seq [.get ptr,.field false,.set value] k))

def parsePair (o) := propagate o 0 3 2 (propagate o 1 5 4 (combine o))

def emptyResult (u w) := seq
  [.i64 4294967296,.set u,.get 0,.get u,.mul,.set w,.get w,.ret]

def outputByte := seq
  [.get 6,.field true,.set 11,.i64 1,.set 16,.get 16,.wrap,.call 4,.extend,.set 15,
   .get 15,.wrap,.get 11,.write,.i64 4294967296,.set 20,.get 15,.get 20,.mul,.set 19,
   .i64 1,.set 21,.get 19,.get 21,.add,.set 18,.get 18,.ret]

def testTag (x y z value yes k) := seq
  [.get 6,.tag,.set x,.i32 value,.set y,.get x,.get y,.eq32,.set z,.get z]
  (.branch yes .done k)

def dispatchTags (v) :=
  testTag 12 13 14 (tests v).yes outputByte
    (testTag 23 24 25 (tests v).no
      (seq [.get 6,.field true,.set 22] (emptyResult 27 26)) (seq [.exitBlock]))

def longInput (o v) := seq
  [.get 0,.wrap,.read,.extend,.set 7,.i64 1,.set 10,.get 0,.get 10,.add,.set 9,
   .get 9,.wrap,.read,.extend,.set 8,.i32 1,.call 0,.get 7,.get 8,.call (atIndex o .pair),.set 6]
  (.block (dispatchTags v) .done)

def entry (o v) := seq [.i64 2,.set 3,.get 1,.get 3,.lt,.set 2,.get 2]
  (.branch (emptyResult 5 4) (longInput o v) (seq [.i64 0,.ret]))

def program (o : Order) (v : Version) : Role → Fn
  | .init => ⟨[],seq [.ret]⟩
  | .identity => ⟨[],seq [.get 0,.ret]⟩
  | .digit => ⟨[i32,i64,i32,i64,i32,i32,i64,i32,i64,i32,i32,i64,i64,i32],parseDigit⟩
  | .pair => ⟨[i64,i32,i64,i32,i32,i64,i64,i64,i64,i32],parsePair o⟩
  | .entry => ⟨[i32,i64,i64,i64,i32,i64,i64,i64,i64,i64,i32,i32,i32,
                i64,i64,i32,i64,i64,i64,i64,i64,i32,i32,i32,i64,i64],entry o v⟩

end ResultWasm
