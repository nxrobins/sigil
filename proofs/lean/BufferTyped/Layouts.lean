import BufferTyped.Programs

namespace BufferTyped
open BufferCore Id

-- These are untrusted hints. Each edge, including a back edge or the
-- untaken arm of a comparison, must independently pass 'target'.
def edge (c : Cursor) (take : Bool := true) : Cursor :=
  match (pending c).2 with
  | .jump k => k
  | .branch _ a b | .loop _ a b => if take then a else b
  | _ => []

def maps (p : Body) : Layout :=
  let start := [Frame.code p]
  let head := edge start
  let live := (out,2)::(i,3)::arguments
  [⟨start,arguments⟩,⟨head,live⟩,⟨edge head,live⟩,⟨edge head false,[(out,2),(len,1)]⟩]

def letters : Layout :=
  let first := edge (edge [.code uppercase])
  let second := edge first
  let small := edge first false
  let next := edge small
  let live := (out,2)::(i,3)::arguments
  let haveB := (b,5)::live
  maps uppercase ++ [⟨second,haveB⟩,⟨small,haveB⟩,⟨next,live⟩,
    ⟨edge second,haveB⟩,⟨edge second false,haveB⟩]

def buckets : Layout :=
  let start := [Frame.code byteSort]
  let reset := edge start
  let after := edge reset false
  let counting := edge after
  let low := edge counting
  let output := edge counting false
  let middle := edge low false
  let high := edge middle false
  let advance := edge (edge low)
  let outer := edge output
  let load := edge outer
  let emit := edge load
  let table := (bins,2)::arguments
  let clearing := (zero,4)::table
  let working := (i,11)::table
  let row := (slot,15)::working
  let small := (c0,18)::row
  let next := (c1,26)::row
  let last := (c2,40)::row
  let final := [(out,63),(len,1)]
  let outerVars := (byte,65)::(outI,64)::(bins,2)::final
  let innerVars := (count,81)::(k,90)::outerVars
  [⟨start,arguments⟩,⟨reset,clearing⟩,⟨edge reset,clearing⟩,⟨after,table⟩,
   ⟨counting,working⟩,⟨low,working⟩,⟨output,[(bins,2),(len,1)]⟩,⟨edge low,small⟩,
   ⟨middle,row⟩,⟨advance,working⟩,⟨edge middle,next⟩,⟨high,row⟩,
   ⟨edge high,last⟩,⟨edge high false,row⟩,⟨outer,outerVars⟩,⟨load,outerVars⟩,
   ⟨edge outer false,final⟩,⟨emit,innerVars⟩,⟨edge emit,innerVars⟩,⟨edge emit false,outerVars⟩]

def layout : Tool → Layout
  | .reverse => maps backwards
  | .upper => letters
  | .sort => buckets

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem validated (t : Tool) : validates (source t) t.program (layout t) = true := by
  cases t <;> decide +kernel

end BufferTyped
