import ReadHelpers.Bounds
import ReadRuntime.Buffer

namespace ReadHelpers.Input
open CsvRead ReadRuntime

inductive Op where
  | pass | tryBytes | utf8 | mapText (code : Nat)
  | negativeLength | negativePointer | reject (code : Nat) | overLimit
  | checkedEnd | orError (code : Nat) | tryEnd | data | selectRange | toVec
  deriving Repr, DecidableEq

/-- Guest::string, Guest::bytes, guest_bytes. Try false means Continue.
    A third target is the compiler's uninhabited discriminant case. -/
def graph : Program Op := [
  [(.pass,.call 1 1),(.pass,.next 2),(.tryBytes,.branch 4 5 (some 3)),
   (.pass,.impossible),(.utf8,.next 6),(.pass,.next 7),(.mapText 400,.next 7),(.pass,.ret)],
  [(.pass,.call 2 1),(.pass,.ret)],
  [(.negativeLength,.branch 1 2),(.negativePointer,.branch 3 2),
   (.reject 400,.next 15),(.overLimit,.branch 5 4),(.reject 413,.next 15),
   (.checkedEnd,.next 6),(.orError 400,.next 7),(.pass,.next 8),
   (.tryEnd,.branch 10 11 (some 9)),(.pass,.impossible),
   (.data,.next 12),(.pass,.next 15),(.selectRange,.next 13),
   (.toVec,.next 14),(.orError 400,.next 15),(.pass,.ret)]]

inductive Value where
  | pair (p n : Int)
  | sized (p : Int) (n : Nat)
  | checked (p n : Nat) (endPos : Option Nat)
  | range (p n stop : Nat)
  | window (p n : Nat)
  | vector (xs : Option Bytes)
  | bytes (xs : Bytes)
  | decoded (s : Option String)
  | text (s : String)
  | error (code : Nat)
  deriving DecidableEq, Repr

abbrev usizeBound := 18446744073709551616
def validate (m : Memory) (size limit : Nat) : Op → Value → Option (Bool × Value)
  | .pass, v => some (false,v)
  | .negativeLength, v@(.pair _ n) => some (decide (n < 0),v)
  | .negativePointer, v@(.pair p _) => some (decide (p < 0),v)
  | .reject code, _ => some (false,.error code)
  | .overLimit, .pair p n => some (decide (n.toNat > limit),.sized p n.toNat)
  | .checkedEnd, .sized p n =>
    let k := p.toNat+n
    some (false,.checked p.toNat n (if k < usizeBound then some k else none))
  | .orError _, .checked p n (some k) => some (false,.range p n k)
  | .orError c, .checked _ _ none | .orError c, .vector none => some (false,.error c)
  | .tryEnd, v@(.range ..) | .tryBytes, v@(.bytes _) => some (false,v)
  | .tryEnd, v@(.error _) | .tryBytes, v@(.error _) => some (true,v)
  | .data, v@(.range ..) => some (false,v)
  | .selectRange, .range p _ k =>
    some (false, if p ≤ k ∧ k ≤ size then .window p (k-p) else .vector none)
  | .toVec, .window p n => some (false,.vector (copyOut m p n))
  | .toVec, .vector none => some (false,.vector none)
  | .orError _, .vector (some xs) => some (false,.bytes xs)
  | .utf8, .bytes xs => some (false,.decoded (String.fromUTF8? (ByteArray.mk xs.toArray)))
  | .mapText c, .decoded none => some (false,.error c)
  | .mapText _, .decoded (some s) => some (false,.text s)
  | _,_ => none

def execute (m size limit p n) (steps := 20) :=
  start graph (validate m size limit) (.pair p n) steps

end ReadHelpers.Input
