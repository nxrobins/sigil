import RecursiveCalls.Evidence

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Each root issues two sibling requests with the same argument. A
-- sibling may re-enter the root at x-1. Index order alone and the
-- argument alone both fail as descent measures.
def forkCode : Fn :=
  ⟨[0,0,0],[⟨[.call 1 1 0,.call 2 1 0,.bin .add 1 1 2],.ret 1⟩]⟩

def peerCode : Fn :=
  ⟨[0,1,0,0,0,0,0],
   [⟨[.lit 2 0,.bin .eq 1 0 2],.branch 1 1 2 0⟩,
    ⟨[.lit 3 1],.ret 3⟩,
    ⟨[.lit 6 1,.bin .sub 5 0 6,.call 4 0 5],.ret 4⟩]⟩

def forkRow (x : Nat) (child : Answer) :=
  record 1 x child (record 1 x child ⟨2*child.value,[]⟩)
def zeroPeer : Answer := ⟨1,[]⟩
def zeroFork := forkRow 0 zeroPeer
def onePeer := record 0 0 zeroFork ⟨2,[]⟩
def oneFork := forkRow 1 onePeer
def forkDef : Definition := ⟨forkCode,⟨4,[zeroFork,oneFork]⟩⟩
def peerDef : Definition := ⟨peerCode,⟨5,[zeroPeer,onePeer]⟩⟩
def selfDef : Definition := ⟨peerCode,⟨6,[zeroPeer,record 0 0 zeroPeer ⟨1,[]⟩]⟩⟩
def tiny : Graph := [forkDef,peerDef,peerDef]
def tinyRanks : Ranks := [[1,3],[0,2],[0,2]]
def savedTiny := capture tiny tinyRanks [0]

theorem siblings :
    certify tiny tinyRanks = true ∧ due oneFork.events = 8 ∧
    executeGroup tiny 4 0 1 ⟨8,[]⟩ = .ok 4 ⟨0,oneFork.events.reverse⟩ ∧
    executeGroup tiny 4 0 1 ⟨7,[]⟩ =
      .short 1 0 (advance ⟨7,[]⟩ (oneFork.events.take 12)) ∧
    executeGroup tiny 3 0 1 ⟨8,[]⟩ = .fault ∧
    executeGroup tiny 4 0 2 ⟨8,[]⟩ = .fault := by decide +kernel

theorem self_recursion :
    certify [selfDef] [[0,1]] = true ∧
    executeGroup [selfDef] 2 0 1 ⟨1,[]⟩ =
      .ok 1 ⟨0,[.leave 0 1,.enter 0 0]⟩ ∧
    certify [selfDef] [[1,1]] = false ∧ certify [selfDef] [[0,4096]] = false := by
  decide +kernel
def revised : Definition := {peerDef with spec.revision := 6}

theorem dependency_edits :
    (checkGroup tiny tinyRanks [0] savedTiny).isSome = true ∧
    (checkGroup [forkDef,peerDef,revised] tinyRanks [0] savedTiny).isSome = true ∧
    (checkGroup [forkDef,revised,peerDef] tinyRanks [0] savedTiny).isSome = false ∧
    (checkGroup tiny [[1,4],[0,3],[0,2]] [0] savedTiny).isSome = false ∧
    (checkGroup tiny tinyRanks [1] savedTiny).isSome = false ∧
    (checkGroup tiny tinyRanks [3] (capture tiny tinyRanks [3])).isSome = false ∧
    (checkGroup tiny tinyRanks [] (capture tiny tinyRanks [])).isSome = false ∧
    (checkGroup tiny [[1,3],[0,2],[0,0]] [0] savedTiny).isSome = false := by
  decide +kernel

def badPeer (a : Answer) := {peerDef with spec.rows := [zeroPeer,a]}
def malformed (f : Fn) := certify [{forkDef with code := f},peerDef,peerDef] tinyRanks

theorem bad_groups :
    certify tiny [[1,3],[0,3],[0,2]] = false ∧
    certify tiny [[1,3],[0],[0,2]] = false ∧
    certify tiny [[1,3],[0,2]] = false ∧
    certify [forkDef,badPeer ⟨3,onePeer.events⟩,peerDef] tinyRanks = false ∧
    certify [forkDef,badPeer ⟨2,[]⟩,peerDef] tinyRanks = false ∧
    certify [forkDef,{peerDef with spec.rows := [zeroPeer]},peerDef] tinyRanks = false ∧
    malformed ⟨[0,0],[⟨[.call 1 0 0],.ret 1⟩]⟩ = false ∧
    malformed ⟨[0,0],[⟨[.call 1 1 1],.ret 1⟩]⟩ = false ∧
    malformed ⟨[0,0],[⟨[.call 1 1 0,.call 1 1 1],.ret 1⟩]⟩ = false ∧
    malformed ⟨[0,0],[⟨[.store 0 0],.ret 0⟩]⟩ = false ∧
    malformed {forkCode with blocks := forkCode.blocks ++ [⟨[.call 1 3 0],.ret 0⟩]} = false := by
  decide +kernel

theorem bad_debits :
    parseOps [.call 0 1 2] = none ∧ parseOps [.pay] = none ∧
    parseOps [.pay,.pay,.call 0 1 2] = none ∧
    parseOps [.pay,.lit 1 1,.call 0 1 2] = none ∧
    parseFn mainFn = none ∧ parseFn mainFn.meter.meter = none ∧
    parseFn (code 1) = none ∧ parseFn (code 1).meter.meter = none := by
  decide +kernel

theorem bad_images :
    exactImage (expected.drop 1) = false ∧
    exactImage (expected ++ [[]]) = false ∧
    exactImage (expected.set 0 syntaxWords.reverse) = false ∧
    exactImage (expected.set 1 []) = false ∧
    exactImage (expected.set 2 ((code 1).words 1)) = false ∧
    exactImage (expected.set 6 ((code 0).words 1)) = false ∧
    exactImage (expected.set 8 ((code 0).words 1)) = false ∧
    exactImage (expected.set 10 (mainFn.words 2)) = false := by
  decide +kernel

end RecursiveCalls
