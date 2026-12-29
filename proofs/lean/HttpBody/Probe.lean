import HttpBody.Continuation

namespace HttpBody.Probe
open HttpHost
open KeyValue (Bytes valueCap)
open HttpWatch.Probe (emit)

/-- Numeric projection for the large real-limit cases. Content is checked
    in the extracted reader on success and in the byte proofs for any size. -/
def verdict (cap count : Nat) (state : End) : Option Int :=
  match state with
  | .pending => none
  | .failed => some (-502)
  | .eof => some (if count > cap then -413 else Int.ofNat count)

def number : Answer → Int
  | .pass bs => bs.length
  | .deny e => e

theorem counted (cap b) :
    (outcome cap b).map number = verdict cap b.bytes.length b.stop := by
  cases b with
  | mk bs state =>
    cases state <;> by_cases h : cap < bs.length <;> simp [verdict,outcome,number,h]

def native (size stride fail mode : Nat) : List Int :=
  let seen := min (valueCap+1) size
  let done := size ≤ valueCap
  let pause := match mode with
    | 1 => 0
    | 2 => size / 2
    | 3 => size
    | _ => valueCap + 1
  let retry := if pause ≤ valueCap then 1 else 0
  let state := if done ∧ fail = 1 then End.failed else .eof
  [↑size,↑stride,↑fail,↑mode,↑seen,retry,if done ∧ fail = 0 then 1 else 0,
    if state = .failed then 1 else 0,(verdict valueCap seen state).getD (-1)]

def pause (mode size : Nat) := match mode with
  | 1 => 0
  | 2 => size/2
  | 3 => size
  | _ => size+1

/-- Test all stop causes at small caps with individual reads, repeated
    interruption and no compression of the actual byte sequences. -/
def small (cap size fail mode : Nat) : Option (List Int) := do
  let bound := cap + 1
  let n := min bound size
  let xs := (List.range n).map fun i => UInt8.ofNat (i*157)
  let interrupt := fun i => if pause mode size = i then [Pull.interrupted 1,.interrupted 1] else []
  let ps := (List.range n).flatMap fun i =>
    interrupt i ++ [.data 1 [UInt8.ofNat (i*157)]]
  let stop := if n = bound then [.exhausted] else interrupt n ++
     (match fail with | 0 => [.zero 1] | 1 => [.fault 1] | 2 => [.bufferError] | _ => [])
  let pulls := ps ++ stop
  let b ← Recover.recover cap [] pulls
  guard (b.bytes = xs)
  let ans := outcome cap b
  let ops := Op.start b :: (pulls.map Op.input ++ [Recover.finalOp ans])
  let cursor ← HttpBody.check cap .idle ops
  guard (cursor = .closed b)
  let m := Listing.branch cap cursor
  guard (Listing.result cursor m = ans)
  guard ((HttpBody.check cap .idle (ops ++ [.input (.zero 1)])).isNone)
  guard ((HttpBody.check cap .idle (ops ++ [.input .exhausted])).isNone)
  guard ((HttpBody.check cap .idle (ops ++ [.start b])).isNone)
  return [↑cap,↑size,↑fail,↑mode,↑xs.length,↑pulls.length,(ans.map number).getD (-1)] ++
    (Listing.path m).map Int.ofNat

def runCases : IO Unit := do
  for n in [0,1,2,3,17,32,33,255,8192,valueCap-1,valueCap,valueCap+1,valueCap+2,valueCap+8193] do
    for stride in [1,7,8191,2*(valueCap+1)] do
      if n ≤ 8192 ∨ stride ≥ 8191 then
        for fault in [0,1] do
          for mode in List.range 4 do
            emit (native n stride fault mode)
  for cap in List.range 10 do
    for n in List.range 14 do
      for fail in List.range 4 do
        for mode in List.range 4 do
          let some row := small cap n fail mode | throw (IO.userError s!"small {cap} {n} {fail} {mode}")
          emit row

end HttpBody.Probe
