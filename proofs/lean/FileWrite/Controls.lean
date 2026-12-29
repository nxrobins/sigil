import FileWrite.Examples

namespace FileWrite.Controls
open Sample

def strings : Nat → List Bytes
  | 0 => [[]]
  | k+1 => [0,10,13,255].flatMap fun b => (strings k).map (b :: ·)

def bytes (xs : Bytes) : List Int := ↑xs.length :: xs.map (fun b => ↑b.toNat)

def encode : Entry → List Int
  | .mediate .enter => [1000]
  | .mediate (.parent s) => 1001 :: bytes s.toUTF8.data.toList
  | .mediate (.resolved .unresolved) => [1002]
  | .mediate (.resolved .noName) => [1003]
  | .mediate (.resolved (.found o)) => [1004,↑o.key]
  | .mediate (.check p a) => [1005,if p = target.path then 1 else 0,if a then 1 else 0]
  | .mediate (.openUnix p) => [1006,if p = target.path then 1 else 0]
  | .refused f traced => [1007,f.code,if traced then 1 else 0]
  | .truncate o => [1008,↑o.key]
  | .io (.offer o bs) => 1009 :: ↑o.key :: bytes bs
  | .io (.commit o bs) => 1010 :: ↑o.key :: bytes bs
  | .io .interrupted => [1011]
  | .io .zero => [1012]
  | .io .failed => [1013]
  | .io (.drop o) => [1014,↑o.key]
  | .io (.reply n) => [1015,n]

def styles : List (List Path × World × List Turn) := [
  ([root],file,[]),
  ([root],file,[.quota 0,.interrupted,.quota 0]),
  ([root],file,[.interrupted,.interrupted,.quota 1,.quota 0]),
  ([root],file,[.failed]),
  ([root],file,[.zero]),
  ([root],file,[.quota 0,.failed]),
  ([root],file,[.quota 1,.interrupted,.zero]),
  ([],file,[]),
  ([[[111,117]]],file,[]),
  ([],{file with parentAndLeaf := fun _ => .unresolved},[]),
  ([],{file with parentAndLeaf := fun _ => .noName},[]),
  ([root],{file with openUnix := fun _ => .noFollow},[]),
  ([root],{file with openUnix := fun _ => .failed},[])]

def observations : IO Unit := do
  for xs in (List.range 5).flatMap strings do
    for ((roots,w,ts),id) in styles.zipIdx do
      let i := {sample with payload := xs}
      let some res := invoke template i [root] roots w ts | throw (IO.userError "call refused")
      unless res.memory = i.mem ∧ res.bump = i.bump do throw (IO.userError "guest mutation")
      let some seen := observed old res.journal target | throw (IO.userError "file lost")
      let row := [Int.ofNat id,res.value] ++ bytes xs ++ bytes seen ++
        (exits xs.length res.journal).flatMap (fun (v,n) => [v,Int.ofNat n]) ++
        [999] ++ res.journal.flatMap encode
      IO.println ("[" ++ String.intercalate "," (row.map toString) ++ "]")

end FileWrite.Controls
