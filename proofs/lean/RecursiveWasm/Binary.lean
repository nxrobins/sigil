import RecursiveCalls.Evidence
import CodecWasm.Frame

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Functional.Wasm (Bytes imports entryType name profile vec kindByte sized wasmSection u frame)

structure Module where
  even : Body
  odd : Body
  main : Body
deriving DecidableEq, Repr

def fromAIR : Module := ⟨lower (code 0).meter 1,lower (code 1).meter 1,lower mainFn.meter 2⟩

def signatures := imports.map Prod.snd ++ [helperType,helperType,entryType]

def header : Bytes :=
  ([0,97,115,109,1,0,0,0] : Bytes) ++
  wasmSection 1 (vec signatures fun t =>
    [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)) ++
  wasmSection 2 (vec imports.zipIdx fun ((field,_),i) =>
    name "sigil" ++ name field ++ [0] ++ u i) ++
  wasmSection 3 [3,8,9,10] ++
  wasmSection 4 [1,0x70,1,3,3] ++
  wasmSection 5 [1,0,1] ++
  wasmSection 6 [1,0x7f,1,0x41,128,8,11] ++
  wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
    name "tool__tool_main" ++ [0,10]) ++
  wasmSection 9 [1,2,0,0x41,0,11,0,3,8,9,10]

def encode (m : Module) : Bytes :=
  header ++ wasmSection 10 (3 :: (sized (fnBytes m.even) ++ sized (fnBytes m.odd) ++
    sized (fnBytes m.main))) ++ profile

def decode (raw : Bytes) : Option Module := do
  guard (raw.length ≤ 2048)
  guard (raw.take header.length == header)
  let 10 :: rest := raw.drop header.length | none
  let (3 :: body,custom) ← frame rest | none
  guard (custom == profile)
  let (first,more) ← frame body
  let (second,last) ← frame more
  let (entry,[]) ← frame last | none
  return ⟨← readBody first,← readBody second,← readBody entry⟩

def canonical (raw : Bytes) : Option Module := do
  let m ← decode raw
  guard (encode m == raw)
  return m

theorem recovered {raw m} (h : canonical raw = some m) :
    decode raw = some m ∧ encode m = raw := by
  cases found : decode raw with
  | none => simp [canonical,found] at h
  | some c =>
    by_cases same : encode c = raw
    · simp [canonical,found,same,guard] at h
      exact ⟨congrArg some h,h ▸ same⟩
    · simp [canonical,found,guard,same] at h
      contradiction

theorem roundtrip : canonical (encode fromAIR) = some fromAIR ∧
    (encode fromAIR).length = 584 := by decide +kernel
end RecursiveWasm
