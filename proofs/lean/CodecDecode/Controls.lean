import CodecDecode.Evidence
import Codec.Controls

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Tests

def require (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

def casesToRun : List (Bytes × Option Bytes) :=
  [([], some []), ([65], none), ([65,65], none), ([65,65,65], none),
   ([84,81,61,61], some [77]), ([84,87,69,61], some [77,97]),
   ([84,87,70,117], some [77,97,110]), ([47,47,47,47], some [255,255,255]),
   ([61,65,65,65],none), ([65,61,65,65],none), ([65,65,61,65],none),
   ([65,65,45,61],none), ([65,65,65,95],none), ([65,66,61,61],none),
   ([65,65,66,61],none), ([65,65,61,61,65,65,65,65],none),
   ([65,65,65,61,65,65,65,65],none), ([65,65,61,61,61],none),
   ([65,65,65,65,65,65,65,10],none), ([65,65,65,65,65,65,66,61],none)]

def compare (t : Kind) (src : Bytes) (out : Option Bytes) : IO (Nat × Nat) := do
  let xs := src.toArray
  let p := entry (tool t)
  let z := plan t xs
  require (z.result == out) "decoder oracle"
  let elapsed := z.steps+1
  let runWith := fun b k => fast (real (tool t)) false p.meter k (begin xs b)
  let early := runWith z.fee z.steps
  require (early.phase == .live z.pc && readResult early == none) "early exposure"
  let cap := (tool t).space xs.size
  let mut n := 0
  let mut partialRuns := 0
  for b in [:z.fee+2] do
    let s := runWith b elapsed
    let u := fast (spec (tool t)) true p elapsed (begin xs b)
    require (s.phase == u.phase && s.world == u.world) "metering"
    let events := if z.fee ≤ b then z.history xs else
      .refused :: strip (z.fee-b) (z.history xs)
    require (s.world.log == events && s.world.credit == b-z.fee &&
      s.world.input == xs && s.world.output == image (delta xs) events) "trace"
    if z.fee ≤ b then
      require (s.phase == .done (packed xs (tag out).length) && readResult s == some (tag out) &&
        s.world.output == some (filled z.bytes cap)) "funded"
      if out.isNone && !z.data.isEmpty then partialRuns := partialRuns+1
    else
      require (s.phase == .exhausted && readResult s == none) "unpaid"
      if let some ys := out then
        if b+1 == z.fee then
          require (s.world.output == some (filled (1::ys) cap)) "hidden bytes"
    n := n+1
  return (n,partialRuns)

def tests : IO Unit := do
  let mut total := 0
  let mut retained := 0
  for t in [Kind.block,.stream] do
    for (src,out) in casesToRun do
      let (n,m) ← compare t src out
      total := total+n
      retained := retained+m
    let (n,_) ← compare t (List.finRange 256) none
    total := total+n
  require (retained > 0) "missing retained data"
  require (chargeDue .block #[65] == 0 && chargeDue .stream #[65] == 3) "length check"
  IO.println s!"Matched {total} paired decoder runs. {retained} malformed returns retained private data."

end Tests

end Codec.Decoders
