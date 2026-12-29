import HttpShim.Progress
import HttpShim.Packet

namespace HttpShim.Probe
open HttpHost HttpWatch HttpExchange
open HttpHost.Controls (raw tag resource)
open HttpWatch.Probe (admission emit)
open HttpExchange.Probe (parser fmt)
open KeyValue (Bytes Slice)

def header : Nat → Bytes
  | 20 => [255]
  | 21 => raw "bad"
  | 22 => raw "x:{{secret:tag"
  | 23 => raw "x:{{secret:none}}"
  | 26 => raw "\r\n  \n"
  | 27 => raw "a:1\nb:2\nbad\nc:3"
  | 28 => raw " 　key :   a:b\r\nkey:two\n :\n"
  | 29 => raw "x:{{secret:tag}}{{secret:tag}}"
  | 32 => List.replicate 8192 32
  | 33 => []
  | 34 => raw "{{secret:tag}}:v"
  | _ => raw "x:{{secret:tag}}"

def policy (f : Nat) : Policy :=
  let v := match f with
    | 25 => [255]
    | 30 => raw "{{secret:no}}"
    | 31 => raw "data\nmore:z"
    | 35 => raw "ok\nbad"
    | _ => raw "test"
  let ms := match f with
    | 10 => [Method.get]
    | 11 => [.post]
    | _ => [.get,.post]
  ⟨if f = 9 then [] else [("api.invalid",ms)],
    if f = 24 then [] else [("tag",v),("tag",raw "other")]⟩

def fixture (k : Kind) (f : Nat) : Call :=
  let url := match f with
    | 6 => [255]
    | 7 => raw "file:///fixture"
    | 8 => raw "http://["
    | _ => raw "http://api.invalid:808"
  let fields := header f
  let m := url ++ [255,0] ++ fields
  let n := Int32.ofNat url.length
  let u : Slice := match f with
    | 2 => ⟨-1,n⟩
    | 3 => ⟨0,-1⟩
    | 4 => ⟨0,65537⟩
    | 5 => ⟨2147483647,n⟩
    | _ => ⟨0,n⟩
  let b : Slice := match f with
    | 9 | 13 => ⟨n,-1⟩
    | 12 => ⟨-1,2⟩
    | 14 => ⟨n,5242881⟩
    | 15 => ⟨2147483647,2⟩
    | _ => ⟨n,2⟩
  let l := Int32.ofNat fields.length
  let x : Slice := match f with
    | 9 | 14 | 17 => ⟨n+2,-1⟩
    | 16 => ⟨-1,l⟩
    | 18 => ⟨-1,8193⟩
    | 19 => ⟨2147483647,l⟩
    | _ => ⟨n+2,l⟩
  ⟨⟨m,m.length,f != 1⟩,u,match k with
    | .get => .get
    | .post => .post b
    | _ => .fields b x (k == .secret)⟩

def peer : Peer := fun _ _ => .response 200 none (HttpBody.Controls.reply 0)

def history (g : Policy) (d : Decision Request) (mode : Nat) : Option History := do
  let .pass q := d | return .localError
  let j := subject parser g peer q false
  let a := admission 0 true
  let xs := HttpBody.Controls.history j 1 0 (if mode = 1 then 1 else 0)
  let outer := xs.filterMap HttpBody.project
  let e ← resolve a j (outer.filterMap erase)
  let t ← HttpExchange.scan j fmt {} outer
  let s ← HttpBody.trace xs
  return .remote a false xs (HttpWatch.Listing.blocks e.mode)
    (HttpExchange.Listing.path j t) (HttpBody.blocks s)

def bytes (s : String) : List Int :=
  let data := raw s
  Int.ofNat data.length :: data.map (fun x => Int.ofNat x.toNat)

def describe : Decision Request → List Int
  | .deny _ => []
  | .pass q => [if q.method = .post then 1 else 0,↑q.fields.length] ++
      q.fields.flatMap fun (k,v) => bytes k ++ bytes v

def exercise (b : HttpShim.Package) (k : Kind) (f mode : Nat) (c : Call) :
    Option (List Int × List Nat × List Nat) := do
  let g := policy f
  let r := resource (if mode = 2 then 30 else 0)
  let d := prepare parser g c
  let h ← history g d mode
  let ans ← dispatch b parser g c peer r fmt h
  let pair := route parser g c peer r h ans.1
  let test := verify b parser g c peer r fmt
  let check := test h
  let os := pair.1
  let path := pair.2
  guard (check os path = some ans ∧ HttpWatch.Controls.policyChecks ans)
  guard ((check os.dropLast path).isNone ∧ (check os (path ++ [102])).isNone)
  guard ((check (os ++ [14]) path).isNone ∧ (check os.reverse path).isNone)
  if !path.isEmpty then
    guard ((check os path.dropLast).isNone ∧ (check os (path.filter (· != 4))).isNone)
  match h with
  | .localError =>
    guard ((test (.remote (admission 0 true) false [] [] [] []) os path).isNone)
    guard (ans.2.after = c.input ∧ ans.2.code < 0 ∧ 63 ∉ path ∧ 68 ∉ path)
  | .remote a abort xs vs ws rs =>
    guard ((test .localError os path).isNone)
    guard ((test (.remote a abort xs vs ws rs.dropLast) os path).isNone)
    guard (63 ∈ path ∧ (68 ∈ path ↔ mode ≠ 1))
    if mode = 0 then guard (returned ans.2 = [255,0,1])
  return ([tag k,↑f,↑mode,ans.2.code,↑ans.2.after.bump,if 68 ∈ path then 1 else 0] ++
    describe d,os,path)

end HttpShim.Probe
