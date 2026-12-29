import HttpHost.Stack
import FileWrite.Input

namespace HttpHost
open KeyValue (Input Bytes valueCap)

structure Packet where
  before : Bytes
  url : Bytes
  body : Bytes
  blob : Bytes
  pad : Bytes

namespace Packet

def memory (a : Packet) := a.before ++ (a.url ++ (a.body ++ (a.blob ++ a.pad)))
def len (a : Packet) := a.url.length + a.body.length + a.blob.length
def input (a : Packet) : Input := ⟨a.memory,1024 + a.len,true⟩
def entry (a : Packet) (k : Kind) := call k a.input 1024 (Int32.ofNat a.len)

structure Valid (a : Packet) (k : Kind) : Prop where
  base : a.before.length = 1024
  shape : match k with
    | .get => a.body = [] ∧ a.blob = []
    | .post => a.url.length = 22 ∧ a.blob = []
    | _ => a.url.length = 22 ∧ a.body.length = 2
  urls : a.url.length ≤ FileWrite.pathCap
  bodies : a.body.length ≤ valueCap
  fields : a.blob.length ≤ 8192
  total : a.memory.length ≤ 16777216

def data (a : Packet) (k : Kind) : Data :=
  let b := FileWrite.Slice.mk (Int32.ofNat (1024 + a.url.length)) (Int32.ofNat a.body.length)
  let x := FileWrite.Slice.mk (Int32.ofNat (1024 + a.url.length + a.body.length))
    (Int32.ofNat a.blob.length)
  match k with
  | .get => .get
  | .post => .post b
  | .hdrs | .secret => .fields b x (k == .secret)

variable {a : Packet} {k : Kind}

theorem arguments_equal (h : a.Valid k) :
    a.entry k = ⟨a.input,⟨1024,Int32.ofNat a.url.length⟩,a.data k⟩ := by
  have sh := h.shape
  cases k <;> simp only at sh <;> obtain ⟨f,g⟩ := sh
  · simp [entry,call,len,data,f,g]
  · simp only [entry,call,len,data,f,g,List.length_nil,Nat.add_zero,
      Nat.add_comm 22 a.body.length,Int32.ofNat_add,show Int32.ofNat 22 = 22 from rfl,
      Int32.add_sub_cancel]
    rfl
  all_goals
    simp only [entry,call,len,data,f,g,show 22+2 = 24 from rfl,
      Nat.add_comm 24 a.blob.length,Int32.ofNat_add,show Int32.ofNat 24 = 24 from rfl,
      Int32.add_sub_cancel]
    rfl

theorem bounds (h : a.Valid k) :
    a.input.bump ≤ a.input.memory.length ∧ a.input.bump < 2147483648 := by
  have m := h.total
  simp only [input,memory,List.length_append,h.base,len] at m ⊢
  omega

theorem slices (h : a.Valid k) :
    FileWrite.copy a.memory FileWrite.pathCap ⟨1024,Int32.ofNat a.url.length⟩ = .ok a.url ∧
    FileWrite.copy a.memory valueCap
      ⟨Int32.ofNat (1024+a.url.length),Int32.ofNat a.body.length⟩ = .ok a.body ∧
    FileWrite.copy a.memory 8192
      ⟨Int32.ofNat (1024+a.url.length+a.body.length),Int32.ofNat a.blob.length⟩ = .ok a.blob := by
  have fits : 1024+a.url.length+a.body.length+a.blob.length ≤ a.memory.length := by
    simp only [memory,List.length_append,h.base]
    omega
  have m := h.total
  have u := FileWrite.input_copy a.memory 1024 a.url.length FileWrite.pathCap
    (by decide) (by omega) (by omega) h.urls
  have b := FileWrite.input_copy a.memory (1024+a.url.length) a.body.length valueCap
    (by omega) (by omega) (by omega) h.bodies
  have f := FileWrite.input_copy a.memory (1024+a.url.length+a.body.length) a.blob.length 8192
    (by omega) (by omega) fits h.fields
  have first : a.memory.drop 1024 = a.url ++ (a.body ++ (a.blob ++ a.pad)) :=
    List.drop_left' h.base
  rw [first,List.take_left] at u
  rw [← List.drop_drop,first,List.drop_left,List.take_left] at b
  rw [← List.drop_drop,← List.drop_drop,first,List.drop_left,List.drop_left,List.take_left] at f
  exact ⟨u,b,f⟩

def decodedFields (a : Packet) (k : Kind) (s : Secrets) : Decision Fields :=
  match k with
  | .get | .post => .pass []
  | .hdrs | .secret => match utf a.blob with
    | none => .deny (-400)
    | some text => parseBlob s (k == .secret) text

theorem payload_ok (h : a.Valid k) (s fs) (good : a.decodedFields k s = .pass fs) :
    payload a.memory s (a.data k) = .pass (a.body,fs) := by
  obtain ⟨_,hb,hf⟩ := slices h
  have small := h.fields
  have size := Int32.toInt_ofNat_of_lt (show a.blob.length < 2^31 by omega)
  have sh := h.shape
  cases k
  · simp only [decodedFields,Decision.pass.injEq] at good
    rw [← good,show a.body = [] from sh.1]
    rfl
  · simp only [decodedFields,Decision.pass.injEq] at good
    simp only [data,payload,hb,good]
  all_goals
    simp only [decodedFields] at good
    simp only [data,payload,hb,readFields,size,readText,hf]
    rw [if_neg (by omega)]
    split at good <;> simp_all

theorem prepared_packet (h : a.Valid k) {p : Parser} {g : Policy} {u text fs}
    (url : utf a.url = some text) (parse : p.parse text = some u)
    (auth : Authorized g.net u (a.data k).method)
    (fields : a.decodedFields k g.secrets = .pass fs) :
    prepare p g (a.entry k) = .pass ⟨u,(a.data k).method,a.body,fs⟩ := by
  rw [arguments_equal h,prepared]
  refine ⟨?_,rfl,payload_ok h _ _ fields⟩
  have ok := (slices h).1
  simp only [destination,input,readText,ok,url,if_true]
  exact validated.mpr ⟨parse,auth⟩

end Packet
end HttpHost
