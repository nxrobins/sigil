import BufferCore.Fast

namespace BufferCore.Controls

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def mutations (t : Tool) (s : Sections) : IO Nat := do
  let targets : List (List Nat × (List Nat → Sections)) := [
    (s.a0, fun a => {s with a0 := a}), (s.a1, fun a => {s with a1 := a}),
    (s.a2, fun a => {s with a2 := a}), (s.a0, fun a => {s with a0 := a,a1 := a})]
  let mut n := 0
  for (raw,replace) in targets do
    for i in [:raw.length] do
      for bad in [raw.set i (raw[i]! ^^^ 1),raw.set i (raw[i]! ^^^ 2^63),
          raw.eraseIdx i,raw.take i ++ [0] ++ raw.drop i] do
        ensure (!matchesTool t (replace bad)) s!"changed {repr t} word {i}"
        n := n+1
    ensure (!matchesTool t (replace (raw ++ [0]))) "trailing word"
  return n

def images (a b c : Sections) : IO Unit := do
  let pairs := [(Tool.reverse,a),(.upper,b),(.sort,c)]
  let mut n := 0
  for (t,s) in pairs do
    for (i,u) in pairs do
      for (j,v) in pairs do
        for (k,w) in pairs do
          ensure (matchesTool t ⟨u.a0,v.a1,w.a2⟩ == (t == i && i == j && j == k))
            "wrong image combination"
    n := n + (← mutations t s)
  IO.println s!"81 stage combinations checked. {n} changed word lists and 12 suffixes refused."

private def oracle (t : Tool) (xs : Array UInt8) : Array UInt8 :=
  match t with
  | .reverse => xs.foldl (fun r v => v :: r) [] |>.toArray
  | .upper => xs.map fun v => if v ≥ 97 && v ≤ 122 then v - 32 else v
  | .sort => (xs.toList.mergeSort (· ≤ ·)).toArray

private def exercise (t : Tool) (xs : Array UInt8) (b : Nat) (metered : Bool) : IO Unit := do
  let p := if metered then t.program.meter else t.program
  let n := xs.size
  let price := if t == .sort then 2*n + 1539 else n+1
  let ptr := (if t == .sort then 2048 else 1024) + n
  let endAt := t.clock xs
  let u := quick p (!metered) endAt (start xs b)
  ensure (u.world.fuel == b-price && u.world.heap.floor == 1024+n) "balance or frame"
  ensure (u.world.log.foldl (fun c e => if e == .debit then c+1 else c) 0 == min price b)
    "debit count"
  ensure ((step p (!metered) u).phase == u.phase) "terminal instability"
  if b < price then
    ensure (u.phase == .refused && u.world.log.head? == some .refused) "missing refusal"
  else
    let v := word (ptr * 4294967296 + n)
    ensure (u.phase == .done v && u.world.heap.top == ptr+n) "bad result or bump"
    ensure (output u.world.heap v == some (oracle t xs)) "output mismatch"
  for i in [0,n/2,n-1] do
    if i < n then ensure (u.world.heap.read (1024+i) == xs[i]?) "modified input"

private def edges : IO Unit := do
  let heap := Heap.start #[]
  for v in [2^63,2^63+1,2^63+2^32,2^64-1] do
    ensure ((output heap (word v)).isNone) "negative result"
  ensure (output heap (word 0) == some #[]) "zero length"
  let s := start #[10,20] 1
  let bad := exec s (.store 0 1)
  ensure (bad.phase == .invalid && bad.world.log.isEmpty) "writable input"
  ensure ((exec s (.load 2 3)).phase == .invalid) "uninitialized register"
  let fresh := exec s (.alloc 2 1)
  ensure ((exec fresh (.load 3 2)).phase == .invalid) "uninitialized heap"
  ensure ((exec (assign s 2 (word (2^32+1024))) (.load 3 2)).phase == .invalid)
    "narrowed address"
  for size in [64511,65536,2^31,2^32,2^64-1] do
    let stop := exec (assign s 2 (word size)) (.alloc 3 2)
    ensure (stop.phase == .noSpace && stop.world.heap.top == 1026 && stop.world.log.isEmpty)
      "failure changed bump"
  ensure ((exec (assign s 2 (word 64510)) (.alloc 3 2)).world.heap.top == 65536) "exact fit"
  ensure ((exec (assign s 2 0) (.alloc 3 2)).world.heap.top == 1026) "zero allocation"

def cases : IO Unit := do
  edges
  let mut n := 0
  let bytes := (Array.range 256).map UInt8.ofNat
  for t in [Tool.reverse,.upper,.sort] do
    for xs in [#[],#[0],#[96,97,122,123,255,0,128],bytes,bytes.reverse,
        Array.replicate 255 1,Array.replicate 256 255,Array.replicate 257 0,
        Array.replicate 4096 97,(Array.range 4096).map (fun i => UInt8.ofNat (31*i+5))] do
      let price := t.cost xs
      for b in [0,1,price-1,price,2^64-1] do
        for metered in [false,true] do
          exercise t xs b metered
          n := n+1
  IO.println s!"{n} AIR executions matched output and fuel controls."

end BufferCore.Controls

def main : IO Unit := BufferCore.Controls.cases
