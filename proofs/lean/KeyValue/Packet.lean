import KeyValue.Stack
import FileWrite.Input

namespace KeyValue

/-- The same two namespace and two binary key bytes in three independent
    guest placements. No assumption about padding or prior file contents. -/
structure Packet where
  before : Bytes
  ns : Bytes
  key : Bytes
  value : Bytes
  pad : Kind → Bytes

namespace Packet

def extra (q : Packet) : Kind → Bytes
  | .put => q.value
  | _ => []

def input (q : Packet) (k : Kind) : Input :=
  ⟨q.before ++ (q.ns ++ (q.key ++ (q.extra k ++ q.pad k))),
    1028 + (q.extra k).length,true⟩

def len (q : Packet) (k : Kind) : Int32 := Int32.ofNat ((q.extra k).length + 4)
def request (q : Packet) (k : Kind) : Call := call k (q.input k) 1024 (q.len k)

def intention (q : Packet) (label : String) (k : Kind) : Intent :=
  ⟨label,q.key,match k with
    | .put => .put q.value
    | .get => .get
    | .delete => .delete⟩

structure Valid (q : Packet) (label : String) : Prop where
  base : q.before.length = 1024
  header : q.ns.length = 2
  text : String.fromUTF8? (ByteArray.mk q.ns.toArray) = some label
  binary : q.key.length = 2
  bound : q.value.length ≤ valueCap
  size : ∀ k, (q.input k).memory.length ≤ 16777216

variable {q : Packet} {label : String}

theorem normalized (q : Packet) :
    q.request .put = ⟨q.input .put,⟨1024,2⟩,⟨1026,2⟩,
      .put ⟨1028,Int32.ofNat q.value.length⟩⟩ := by
  simp only [request,call,len,extra,Int32.ofNat_add,
    show Int32.ofNat 4 = 4 from rfl,Int32.add_sub_cancel]
  rfl

theorem size_at (base : q.before.length = 1024) (header : q.ns.length = 2)
    (binary : q.key.length = 2) (k) :
    1028 + (q.extra k).length ≤ (q.input k).memory.length := by
  simp only [input,List.length_append,base,header,binary]
  omega

theorem slices (h : q.Valid label) (k) :
    let m := (q.input k).memory
    FileWrite.copy m namespaceCap ⟨1024,2⟩ = .ok q.ns ∧
    FileWrite.copy m keyCap ⟨1026,2⟩ = .ok q.key ∧
    FileWrite.copy m valueCap ⟨1028,Int32.ofNat (q.extra k).length⟩ = .ok (q.extra k) := by
  let m := (q.input k).memory
  have n : 1028 + (q.extra k).length ≤ m.length := size_at h.base h.header h.binary k
  have small : (q.extra k).length ≤ valueCap := by
    cases k
    · exact h.bound
    all_goals exact Nat.zero_le _
  have a := FileWrite.input_copy m 1024 2 namespaceCap (by decide) (by decide)
    (by omega) (by decide)
  have b := FileWrite.input_copy m 1026 2 keyCap (by decide) (by decide)
    (by omega) (by decide)
  have c := FileWrite.input_copy m 1028 (q.extra k).length valueCap (by decide)
    (by unfold valueCap FileWrite.bodyCap at small; omega) n small
  have start : m.drop 1024 = q.ns ++ (q.key ++ (q.extra k ++ q.pad k)) :=
    List.drop_left' h.base
  have key : m.drop 1026 = q.key ++ (q.extra k ++ q.pad k) := by
    rw [show 1026 = 1024 + 2 from rfl,← List.drop_drop,start]
    exact List.drop_left' h.header
  have body : m.drop 1028 = q.extra k ++ q.pad k := by
    rw [show 1028 = 1026 + 2 from rfl,← List.drop_drop,key]
    exact List.drop_left' h.binary
  rw [start,List.take_left' h.header] at a
  rw [key,List.take_left' h.binary] at b
  rw [body,List.take_left] at c
  exact ⟨a,b,c⟩

theorem decoded (h : q.Valid label) (k) :
    decode (q.request k) = .ok (q.intention label k) := by
  obtain ⟨a,b,c⟩ := slices h k
  apply KeyValue.decoded.mpr
  cases k
  · rw [normalized]
    exact ⟨rfl,q.ns,a,h.text,b,by simp only [payload,extra] at c ⊢; rw [c]; rfl⟩
  · simp only [request,call,len,extra,List.length_nil,Nat.zero_add,
      show Int32.ofNat 4 - 2 = 2 by decide +kernel]
    exact ⟨rfl,q.ns,a,h.text,b,rfl⟩
  · simp only [request,call,len,extra,List.length_nil,Nat.zero_add,
      show Int32.ofNat 4 - 2 = 2 by decide +kernel]
    exact ⟨rfl,q.ns,a,h.text,b,rfl⟩

theorem authorized (h : q.Valid label) {p : Policy} {root} (k)
    (grant : first label (p.roots (q.intention label k).op) = some root) :
    Permitted p (q.request k) (q.intention label k) ⟨root,p.naming q.key⟩ :=
  ⟨decoded h k,rfl,(ordered ..).mp grant⟩

end Packet
end KeyValue
