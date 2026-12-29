import SourceShim.Contract

namespace SourceShim.Samples
open HostSources
open Lean (Json toJson)

def log (xs : List Json) := IO.println (Json.arr xs.toArray).compress

def settings : Nat → Grants
  | 0 => {}
  | 1 => {time := [some (-403)],random := [some 1]}
  | 2 => {time := [none,some 0,some 8],random := [none,some 33,some 2]}
  | 3 => {time := [some (-9223372036854775808),none],random := [some 18446744073709551615,none]}
  | 4 => {time := List.replicate 256 (some 9223372036854775807),
          random := List.replicate 256 (some 7)}
  | 5 => {time := [some 9],random := [some 12,some 0]}
  | _ => {time := List.replicate 257 (some 6),random := [some 5]}

def input (n : Nat) : KeyValue.Input :=
  ⟨List.replicate (KeyValue.capacity KeyValue.page (1024+n)) 0,1024+n,true⟩

def enabled : Filter := ⟨true,true,true⟩

def signalJson : Trace → Json
  | .entry yes => toJson yes
  | .exit code n => toJson (code,n)

def native (b : Package) (m g n limit : Nat) : IO Unit := do
  let t := if m = 0 then Tool.clock else if m = 1 then .draw else .next
  let s : Service := {resource := {budget := limit}}
  let i : Invocation := ⟨t,settings g,input n,n,none,s,s⟩
  let some y := i.run b | throw (IO.userError "unrecognized guest")
  let (code,bytes,signals) : Int × Bytes × Signals ← match y with
    | .invalid => pure (2,[],[])
    | .time r =>
      let ok := r.result.isSome
      pure (if ok then 0 else 3,if ok then clockBytes i.initial r else [],
        clockSignals enabled r.reading.log)
    | .random r => do
      let some z := r.history.getLast? | throw (IO.userError "empty history")
      pure (min 0 r.code,if r.code < 0 then [] else returned z,
        drawSignals enabled (r.history.flatMap Result.log))
  log [toJson m,toJson g,toJson n,toJson limit,toJson code,
    toJson (bytes.map UInt8.toNat),toJson (signals.map (signalJson ·.2))]

def cases (b : Package) : IO Unit := do
  for m in List.range 3 do
    for g in List.range 7 do
      for n in [0,1,2,7,8,9,15,16,17,31,127] do native b m g n 65536
  for g in List.range 5 do native b 0 g 64512 65536
  for m in [1,2] do
    for (n,r) in [(32255,65536),(32256,65536),(32257,65536),(32257,65539),
        (32257,131071),(32257,131072),(64512,65536),(64512,131072),
        (65535,131072),(65536,196608),(65537,196608)] do
      native b m 1 n r

end SourceShim.Samples
