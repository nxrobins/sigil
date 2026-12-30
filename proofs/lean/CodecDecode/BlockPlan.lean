import CodecDecode.Groups

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def bc (xs : Array Byte) := xs.size/4*3+1

def writeOne (xs : Array Byte) (j m : Nat) (l : History) :=
  emit xs (j+1) (hi m) l

def writeTwo (xs : Array Byte) (j m : Nat) (l : History) :=
  emit xs (j+2) (mid m) (writeOne xs j m l)

def writeThree (xs : Array Byte) (j m : Nat) (l : History) :=
  emit xs (j+3) (lo m) (writeTwo xs j m l)

-- The short-list branch is unreachable after the initial length check.
def groups (xs : Array Byte) (i : Nat) (ys : Bytes) (log : History) : Bytes → Report
  | [] => good 1 6 ys log
  | a::v::c::d::tail =>
    let l := read4 i a v c d log
    if index a = 64 then bad 2 3 7 ys l else
    if index v = 64 then bad 4 3 10 ys l else
    if c = 61 then
      if d ≠ 61 then bad 7 3 17 ys l else
      if tail ≠ [] then bad 10 3 28 ys l else
      let m := join (index a) (index v) 0 0
      if m/65536*65536 = m then
        .prefix 19 3 (groups xs (i+4) (ys++[hi m]) (writeOne xs ys.length m l) tail)
      else bad 13 3 34 ys l
    else
      let l' := answer c l
      if index c = 64 then bad 7 4 18 ys l' else
      if d = 61 then
        if tail ≠ [] then bad 12 4 28 ys l' else
        let m := join (index a) (index v) (index c) 0
        if m/256*256 = m then
          .prefix 22 4 (groups xs (i+4) (ys++[hi m,mid m]) (writeTwo xs ys.length m l') tail)
        else bad 16 4 38 ys l'
      else
        let l'' := answer d l'
        if index d = 64 then bad 10 5 23 ys l'' else
        let m := join (index a) (index v) (index c) (index d)
        .prefix 21 5 (groups xs (i+4) (ys++[hi m,mid m,lo m])
          (writeThree xs ys.length m l'') tail)
  | _ => bad 0 0 2 ys log

def forecastB (xs : Array Byte) :=
  if xs.size/4*4 = xs.size then
    Report.prefix 3 0 (groups xs 0 [] (initLog xs (bc xs)) xs.toList)
  else bad 1 0 2 [] (initLog xs (bc xs))

def timeB (n : Nat) := 21*(n/4) + if n = 0 then 1 else 2
def priceB (n : Nat) := 5*(n/4)+1

end Codec.Decoders
