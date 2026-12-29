import RuntimeImports.Probe

namespace RuntimeImports.Controls
open HttpWatch.Probe (emit)
open Probe

def changed (c : Call) (r : Record) : IO Nat := do
  let check := matchesCall c
  if !check r then throw (IO.userError "valid record")
  let drift := {r.final with state.fuel := r.final.state.fuel+1}
  let unseen := {r.final with state.heap.size := r.final.state.heap.size+1}
  let edits := [{r with call.phase := .start}, {r with abi.space := "ffi"},
    {r with effect := .paid 8}, {r with detail := some 10},
    {r with result := .done (some 88)}, {r with final := drift},
    {r with final := unseen}, {r with final.exhausted := !r.final.exhausted},
    {r with path := r.path ++ [(0,0)]}, {r with call.solver := false}]
  for e in edits do
    if check e then throw (IO.userError "edited record")
  return edits.length

def program (p : Package) : IO Nat := do
  let mut count := 0
  for g in p.graphs, i in List.range p.graphs.length do
    for row in g, j in List.range g.length do
      for alt in [row ++ [1],if row = [] then [0] else []] do
        if linked {p with graphs := p.graphs.set i (g.set j alt)} then throw (IO.userError "changed graph")
        count := count + 1
  for s in p.abi, i in List.range p.abi.length do
    for alt in [{s with space := "ffi"},{s with name := ""},{s with args := s.args ++ [.i64]},
        {s with results := s.results ++ [.i32]}] do
      if linked {p with abi := p.abi.set i alt} then throw (IO.userError "changed binding")
      count := count + 1
  for alt in [{p with parent.limits := []},{p with limits := [65536,1073741825]},
      {p with limits := [65535,1073741824]}, {p with abi := p.abi.reverse},
      {p with graphs := p.graphs.reverse}] do
    if linked alt then throw (IO.userError "changed package")
    count := count + 1
  return count

def sample (p : Package) : IO Nat := do
  let mut total := 0
  for j in List.range 5 do
    for ptr in [0,1024,65535,65536,65537,4294967295] do
      for i in List.range 9 do
        if i != 2 && (ptr != 1024 || j != 4) then continue
        for n in ([-2147483648,-1,0,1,2,65535,65536,131072,2147483647] : List Int32) do
          if i != 2 && i != 0 && n != 0 then continue
          for fuel in [0,1,42,2147483647,18446744073709551615] do
            if i == 2 && fuel != 42 then continue
            for limit in [65536,65537,131071,131072,262144] do
              if i != 2 && limit != 65536 then continue
              let c := call j ptr i n fuel limit
              let r := expected c
              if !verify p c r then throw (IO.userError "run")
              emit (row j ptr i n fuel limit r)
              total := total + (← changed c r)
  return total

def controls (p : Package) : IO Unit := do
  let edits ← sample p
  for i in List.range 9 do
    for n in ([-1,0,1,2,65536] : List Int32) do
      if i != 0 && i != 2 && n != 0 then continue
      for boot in [false,true] do
        for limit in [65536,65537,131072] do
          for fuel in [0,1,2,3,4,65539] do emit (fixed i n boot limit fuel)
  for other in [false,true] do
    for sh in shapes do
      for output in cuts other sh do emit output
  let mut paths := 0
  for i in List.range 9 do
    let c := call 4 1024 i 1 42 65536
    let r := expected c
    for k in List.range r.path.length do
      for path in [r.path.take k,r.path.eraseIdx k,r.path.set k (88,88)] do
        if matchesCall c {r with path} then throw (IO.userError "path")
        paths := paths + 1
    for bad in [{c with budget := 41}, {c with budget := 2^64}, {c with limit := 65535},
        {c with limit := ceiling+1}, {c with start.heap.bump := 2^32}] do
      if verify p bad (expected bad) then throw (IO.userError "bounds")
  emit [↑edits,↑paths,↑(← program p),45]

end RuntimeImports.Controls
