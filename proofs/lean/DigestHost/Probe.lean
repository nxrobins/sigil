import DigestHost.Startup

namespace DigestHost.Probe
open KeyValue (Resource)

def lengths : List Nat := [0,1,2,3,7,31,32,54,55,56,57,63,64,65,110,111,112,113,127,128,129,257]

def data (n : Nat) : Bytes :=
  if n = 3 then [97,98,99] else (List.range n).map fun i => (37*i+11).toUInt8

def input (k : Kind) (j : Nat) : Call :=
  let n := lengths[j]?.getD 0
  let mem := 90 :: data n ++ [15]
  let arg := match j with
    | 23 => (⟨-1,5242881⟩ : FileWrite.Slice)
    | 24 => ⟨1,-1⟩
    | 25 => ⟨1,5242881⟩
    | 26 => ⟨2,1⟩
    | 27 => ⟨2147483647,0⟩
    | _ => ⟨1,Int32.ofNat n⟩
  ⟨k,⟨mem,mem.length,j != 22⟩,arg⟩

def resource (m : Nat) : Resource :=
  {canGrow := m != 1,canBump := m != 2,canCopy := m != 3}

def allOn : Filter := ⟨true,true,true⟩

def describe (i j m : Nat) (v : View) (e : Evidence) : List Int :=
  let entries := e.diagnostics.filter (fun | .entryNotRequired _ => true | _ => false)
  let exits := e.diagnostics.filterMap (fun | .exit _ z n => some (z,n) | _ => none)
  let attempts := e.actions.filter (fun | .store _ => true | _ => false)
  let bs := e.actions.findSome? (fun | .compute _ bs => some bs | _ => none)
  let (z,n) := exits.headD (0,0)
  [↑i,↑j,↑m,v.value,↑entries.length,↑attempts.length,↑exits.length,z,↑n] ++
    (bs.getD []).map (fun b => Int.ofNat b.toNat)

def sample (pkg : Package) (i j m : Nat) : Option (List Int × Evidence) := do
  let k := if i = 0 then Kind.sha256 else .sha512
  let c := input k j
  let r := resource m
  let e := expected c r allOn (plan c)
  let v ← verify pkg c r allOn e
  let w ← invoke (pkg.suite.image k) k c.input c.arg.ptr c.arg.len r
  guard (v.value = w.value ∧ v.after.bump = w.after.bump ∧ v.after.exports = w.after.exports)
  guard (v.after.memory == w.after.memory)
  match DirectoryHost.exposure v with
  | .error er => guard (v.value < 0 ∧ er = -v.value)
  | .ok bs => guard (0 ≤ v.value ∧ bs = digest k (data (lengths[j]?.getD 0)))
  return (describe i j m v e,e)

end DigestHost.Probe
