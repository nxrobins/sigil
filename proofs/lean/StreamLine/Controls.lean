import StreamLine.Examples

namespace StreamLine.Controls
open Functional.Pilot

def inputs : Nat → List Bytes
  | 0 => [[]]
  | n+1 => (inputs n).flatMap (fun xs => [0,10,13,255].map (fun x => xs ++ [x]))

def split (n : Nat) : Choice := ⟨n%4,n%2,n%3⟩
def once (_ : Nat) : Choice := ⟨4,0,0⟩
def serial (_ : Nat) : Choice := {}

def bytes (xs : Bytes) := xs.length :: xs.map UInt8.toNat

def describe : Op → List Nat
  | .start i o => [0,i,o]
  | .read i cap => [1,i,cap]
  | .write o offer => 2 :: o :: bytes offer
  | .close i => [3,i]

def describeEvent : Event → List Nat
  | .ask n op => 0 :: n :: describe op
  | .delay n => [1,n]
  | .commit n op xs => 2 :: n :: (describe op ++ bytes xs)
  | .reply n good => [3,n,if good then 1 else 0]
  | .cancel => [4]

def compare (i : Image) (engine : Engine) (p : Policy) (schedule : Schedule)
    (xs : Bytes) (expected : List Event) : IO Unit := do
  let some trace := emit i engine p schedule (2*xs.length+4) xs
    | throw (IO.userError "no events")
  unless trace == expected && acceptsOutput i engine p trace (through xs) do
    throw (IO.userError "wrong stream behavior")

def observations : IO Unit := do
  let mut total := 0
  let p := Examples.policy
  for xs in ([0,1,2,3,4].flatMap inputs) ++ [[65,66,67,68,69,70,10,88,89],
      [0,0,255,255,13,13,13,13,10],List.replicate 16 255] do
    for service in [serial,split,once] do
      let events := session p service (2*xs.length+4) xs
      for l in [Layout.normal,Layout.early] do
        for engine in [Engine.air,Engine.wasm] do
          compare (reference l) engine p service xs events
          total := total + 1
      IO.println (toString (bytes xs ++ bytes (view events).received ++
        bytes (view events).written ++ [requests events] ++ events.flatMap describeEvent))
  unless total == 4128 do throw (IO.userError "incomplete coverage")

end StreamLine.Controls
