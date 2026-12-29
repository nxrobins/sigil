import DirectCalls.Evidence

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace Controls
open Codec (Tool)
open CodecWasm (binary parse expected launch valid)
open Example

def expect (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

def tests : IO Unit := do
  let some run := check library client saved | throw (IO.userError "missing client")
  let past := [Token.leave 4 55,.enter 4 55]
  let mut n := 0
  for x in [:64] do
    let y := (Codec.digit x).val
    let once := [Token.enter 2 x,.enter 0 x,.leave 0 y,.enter 1 y,.leave 1 x,.leave 2 x]
    let calls := once ++ once
    for b in [:8] do
      let actual := run x ⟨b,past⟩
      let wanted : Finish := if b ≥ 6 then .ok x ⟨b-6,calls.reverse ++ past⟩ else
        let id := [2,0,1,2,0,1][b]!
        let stop := [0,1,3,6,7,9][b]!
        .short id (if id = 1 then y else x) ⟨0,(calls.take stop).reverse ++ past⟩
      expect (actual == wanted) "online trace"
      n := n + 1
    let changed := client.spec.rows.set x ⟨x+1,one x ++ one x⟩
    let stale := client.spec.rows.set x ⟨x,one x⟩
    for rows in [changed,stale] do
      let d := {client with spec.rows := rows}
      expect (check library d (pin library d)).isNone "new invalid claim"
  expect (run 64 ⟨8,past⟩ == .fault) "argument"
  expect (run (2^64) ⟨8,past⟩ == .fault) "oversize argument"
  let ext := library ++ [provider .streamEncode]
  expect (check ext client saved).isSome "unrelated import"
  expect (check ext {client with spec.revision := 2} saved).isNone "client revision"
  expect (check library client {saved with ticket.cells := []}).isNone "empty dependencies"
  for i in [:3] do
    let some d := library[i]? | throw (IO.userError "index")
    let revision := {d with spec.revision := 2}
    let spare := {d with code.slots := d.code.slots ++ [0]}
    for edit in [revision,spare] do
      let g := library.set i edit
      expect (check g client saved).isNone "stale dependency"
      expect (check g client (pin g client)).isSome "compatible update"
    let cut := library.set i {d with spec.rows := []}
    expect (check cut client (pin cut client)).isNone "empty contract"
  let mixed := [provider .streamEncode,provider .streamDecode,wrapper]
  expect (check mixed client saved).isNone "old graph"
  expect (check mixed client (pin mixed client)).isSome "new graph"
  let bad : List Op := [.pay,.load 1 0,.store 0 1,.alloc 1 0,.call 1 2 0,.call 1 3 0,
    .call 0 1 0,.copy 1 2,.bin .div 1 0 1,.lit 1 (2^63)]
  for op in bad do
    let u := {wrapper with code.blocks := [⟨[op],.ret 1⟩]}
    expect (build (library.set 2 u)).isNone "invalid operation"
  for exit in [Exit.loop 0 0 0,.jump 0,.jump 1,.ret 1] do
    let u := {wrapper with code.blocks := [⟨[],exit⟩]}
    expect (build (library.set 2 u)).isNone "invalid exit"
  IO.println s!"Checked {n} nested executions, 128 changed claims and dependency controls."

def tools := [Tool.encode,.streamEncode,.decode,.streamDecode]

def swaps : IO Unit := do
  let mut accepted := 0
  let mut total := 0
  let mut denied := 0
  for t in tools do
    let original := binary (mix t t)
    let prior := bind t (provider t) original
    for v in tools do
      let raw := binary (mix t v)
      let some m := parse raw | throw (IO.userError "relinked module")
      expect (valid m && m == mix t v) "decoded replacement"
      if t != v then
        for u in tools do
          expect (launch u raw expected #[] 100).isNone "changed launch"
          denied := denied + 1
      for u in tools do
        let d := provider u
        let fresh := inspect t d raw (bind t d raw)
        expect (fresh == (t.encoder == u.encoder && t.encoder == v.encoder)) "role"
        expect (inspect t d raw prior == (t == u && t == v)) "stale caller"
        if fresh then accepted := accepted + 1
        total := total + 1
    let d := {(provider t) with spec.revision := 2}
    expect (!inspect t d original prior && inspect t d original (bind t d original)) "revision"
    for raw in [original.drop 1,original ++ [0],original.set 0 1] do
      expect (!inspect t d raw (bind t d raw)) "invalid bytes"
  IO.println s!"Accepted {accepted}/{total} fresh combinations. Refused {denied} legacy launches."

end Controls

end DirectCalls
