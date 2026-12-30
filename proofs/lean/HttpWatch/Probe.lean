import HttpWatch.Observation

namespace HttpWatch.Probe
open HttpHost
open HttpHost.Controls (initial target parser policy)

def admission (n : Nat) (spawn := true) : Admission :=
  ⟨(List.range n).map fun i => .add i i,n,n,[],spawn⟩

def job (n mode : Nat) : Job :=
  let redirect := if mode = 1 ∨ mode = 2 then n-1 else if mode = 6 then 1 else n
  let peer : Peer := fun i _ =>
    if i < redirect then .response 307 (some target.absolute) ⟨[],.eof⟩
    else match mode with
    | 0 => .response 418 none ⟨[],.eof⟩
    | 3 => .failed
    | 4 => .pending
    | _ => .response 200 none ⟨[0,255,1],if mode = 2 then .failed else .eof⟩
  ⟨parser 0,(policy 0).net,peer,⟨initial,.get,[],[]⟩,mode == 4⟩

def timeoutEvents : List Event := [.caller .dropTx,.caller .expire,.caller .dropRx]

def schedule (j : Job) (mode : Nat) : List Event :=
  if mode = 6 then timeoutEvents ++
    j.script.map fun t => .worker t (posted (.closed 0 .timeout) t)
  else
    j.script.map beforeReturn ++ [.caller .dropTx] ++ (mail j.work).map caller ++
      (if mode = 4 then [.caller .disconnect] else []) ++ [.caller .dropRx]

def value : Answer → Int
  | .pass xs => if xs = [0,255,1] then 3 else -1
  | .deny code => code

/-- The deliberately malformed seven-Hop test uses the defensive
    fallback path. There is no such job in the service model. -/
def sample (prior n mode : Nat) : Option (List Int) := do
  let a := admission prior
  let pool ← a.admit
  let live := reserve (a.schedule 0) == .held
  let j := job n mode
  let xs := if live then schedule j mode else []
  let code ← if mode = 5 && live then do
      let path ← Listing.route Listing.graph .exhausted
      guard (path = Listing.blocks .exhausted)
      pure (-502 : Int)
    else do
      let e ← resolve a j xs
      let ans ← releaseAt Listing.graph e (Listing.blocks e.mode)
      pure (value ans)
  if mode ≠ 5 ∧ live then
    let u ← replay j a.ticket ⟨pool,[],.starting⟩ xs
    guard (u.pool.count = prior ∧ u.pool.slots[a.ticket]? = some .spent)
  let reads := (j.script.filter fun t => match t with | .body _ => true | _ => false).length
  let failed := xs.any fun e => match e with | .worker (.post _) (some false) => true | _ => false
  return [↑prior,↑n,↑mode,code,1,if live then 1 else 0,if live then ↑reads else 0,
    if live && mode == 4 then 1 else 0,if failed then 1 else 0]

def emit (row : List Int) : IO Unit :=
  IO.println ("[" ++ String.intercalate "," (row.map toString) ++ "]")

def one (prior n mode : Nat) : IO Unit := do
  let some row := sample prior n mode | throw (IO.userError "invalid probe")
  emit row

def controls : IO Unit := do
  for prior in [0,63,64,65] do
    for n in List.range 7 do
      for mode in List.range 5 do
        if !(n == 0 && [1,2].contains mode || n == 6 && [3,4].contains mode) then
          one prior n mode
    one prior 7 5
  one 0 0 6

end HttpWatch.Probe
