import HostSources.Claims

namespace HostSources.Controls
open KeyValue (Input Resource)

def emit (xs : List Int) : IO Unit :=
  IO.println ("[" ++ String.intercalate "," (xs.map toString) ++ "]")

def bytes (bs : Bytes) : List Int := bs.map (fun b => ↑b.toNat)

def payload (xs : Bytes) : List Int :=
  ↑xs.length :: bytes xs

def action : Action → List Int
  | .enter b => [0,if b then 1 else 0]
  | .words k => [1,↑k]
  | .request n => [2,↑n]
  | .failed n => [3,↑n]
  | .received n => [4,↑n]
  | .lookup => [5]
  | .growth n => [6,↑n]
  | .bump n => [7,↑n]
  | .copy p n => [8,↑p,↑n]
  | .exit z n => [9,z,↑n]
  | .reply z => [10,z]

def row (start : Nat) (r : Result) : List Int :=
  let state : Int := match r.next with
    | .denied => -1
    | .live => -2
    | .fixed x => ↑x.toNat
  [r.code,state,↑r.after.bump,↑r.after.memory.length] ++
    payload ((r.after.memory.drop start).take (r.after.bump-start)) ++
    [Int.ofNat r.log.length] ++ r.log.flatMap action

def timeCases : List (List (Option Int64)) :=
  [[],[none],[none,none],[some 0],[some (-403)],[none,some 93,some 88],
   [some 9223372036854775807],[some (-9223372036854775808)],[some (-1),none]]

def times (b : Bundle) : IO Unit := do
  for (ts,k) in timeCases.zipIdx do
    for (w,idx) in ([none,some 0,some 1,some 1779177600000,some (2^63),some (2^64+1)] : List Wall).zipIdx do
      for style in List.range 4 do
        let r : Resource := match style with
          | 1 => {canBump := false}
          | 2 => {budget := 65536}
          | _ => {}
        let m : Input := ⟨List.replicate (if style = 3 then 1040 else 1024) 0,1024,true⟩
        let some (.time a) := call b .clock {time := ts} m 1024 0 w {} {resource := r}
          | throw (IO.userError "clock refused")
        let trace := a.reading.log.flatMap fun x => match x with
          | .enter y => [if y then (1 : Int) else 0]
          | .request => [2]
          | .observed _ => [3]
          | .exit z => [4,z.toInt]
        emit ([0,↑k,↑idx,↑style,a.reading.raw.toInt,↑a.actions.length,↑a.after.bump,
          ↑a.after.memory.length,match a.result with | none => -1 | some z => ↑z] ++
          bytes (clockBytes m a) ++ trace)

def entropy (n : Nat) : Bytes := (List.range n).map fun j => (j*17+99).toUInt8

def setup (k : Nat) (x : UInt64) (n : Nat) : Grants × Service × Service :=
  let seeded : Grants := {random := [none,some x,some 8]}
  let live : Grants := {random := [none]}
  let one : Service := {entropy := .data [12]}
  let all : Service := {entropy := .data (entropy n)}
  match k with
  | 0 => ({},{},{})
  | 1 => (seeded,{},{})
  | 2 => (seeded,{resource := {canGrow := false}},{})
  | 3 => (seeded,{resource := {canCopy := false}},{resource := {canBump := false}})
  | 4 => (seeded,{},{resource := {canCopy := false}})
  | 5 => (seeded,{},{})
  | 6 => (live,one,all)
  | 7 => (live,{entropy := .error 1},all)
  | 8 => (live,one,{entropy := .error 2})
  | 9 => (live,one,{entropy := .data []})
  | 10 => ({random := [some x,some 0]},{},{})
  | _ => ({time := List.replicate 257 none},{},{})

def draws (b : Bundle) (t : Tool) (x : UInt64) (a : Int32) (k : Nat) : IO Unit := do
  let n := if a.toInt > cap then 0 else a.toInt.toNat
  let base := 1024+n
  let m : Input := ⟨List.replicate base 0,base,k != 5⟩
  let (g,u,v) := setup k x n
  let tag : Int := if t = .draw then 1 else 2
  let head := [tag,↑x.toNat,a.toInt,↑k]
  match call b t g m 1024 a none u v with
  | some .invalid => emit (head ++ [-808])
  | some (.random out) =>
    emit (head ++ [out.code,↑out.history.length] ++ out.history.flatMap (row base))
  | _ => throw (IO.userError "draw refused")

def observations (b : Bundle) : IO Unit := do
  times b
  for t in [Tool.draw,.next] do
    for x in ([1,2,17,42,4294967296,9223372036854775808,18446744073709551615] : List UInt64) do
      for a in ([-2147483648,-1,0,1,2,7,8,9,15,16,17,23,24,25,31,32,33,63,64,65,65537,2147483647] : List Int32) do
        for k in List.range 12 do draws b t x a k
    for n in ([65535,65536] : List Int32) do
      draws b t 1 n 1
      draws b t 1 n 6

end HostSources.Controls
