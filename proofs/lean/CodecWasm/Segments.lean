import CodecWasm.Arithmetic
import CodecWasm.Page
import CodecWasm.Calls

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def prepend (code : List Ins) (p : PC) : PC := ⟨code.foldr Code.op p.code,p.labels⟩

def work (o : Op) := match o with
  | .call .. => 147
  | _ => (emit o).length

def Clean (s : State) := s.phase ≠ .fault ∧ s.phase ≠ .noSpace
def exec (t : Tool) := perform (real t) false

def Segment (t : Tool) (ts : List Nat) (o : Op) (p : PC) (s : State) :=
  ∃ k, k ≤ work o ∧
    walk (candidate t).auxiliary k (image ts (prepend (emit o) p) s) =
      image ts p (exec t s o)

theorem set_value {ts : List Nat} {i : Nat} {ty} (slot : ts[i]? = some ty)
    (f : Body) (r : Regs) (n : Nat) (p : PC) (w : Store) :
    action f (.set i) p (locals ts r) [value ty n] w =
      .live p (locals ts (put r i n)) [] w := by
  have e : (locals ts r i).isSome = true := by simp [locals,slot]
  simp [action,e,change_slot slot]

theorem literal {ts : List Nat} {i : Nat} (slot : ts[i]? = some 0) (t x p j r w) (small : x < 2^63) :
    Segment t ts (.lit i x) p ⟨.live j,r,w⟩ := by
  refine ⟨2,Nat.le_refl _,?_⟩
  simp only [exec,perform,act,evaluate,if_pos small]
  exact set_value slot (candidate t).auxiliary r x p (memory w)

theorem copy {ts : List Nat} {i j : Nat} (dst : ts[i]? = some 0)
    (src : ts[j]? = some 0) (t p k r w)
    (ok : Clean (exec t ⟨.live k,r,w⟩ (.copy i j))) :
    Segment t ts (.copy i j) p ⟨.live k,r,w⟩ := by
  cases get : r j with
  | none => simp [Clean,exec,perform,act,evaluate,get,fault] at ok
  | some a =>
    refine ⟨2,Nat.le_refl _,?_⟩
    have read := local_read src get
    simp only [emit,prepend,List.foldr,walk,image,step,action,read,exec,perform,act,evaluate,get]
    exact set_value dst (candidate t).auxiliary r a p _

theorem read_local {r : Locals} {i v} (h : r i = some v) (f p s w) :
    action f (.get i) p r s w = .live p r (v::s) w := by simp [action,h]

theorem scalar {ts : List Nat} {i j l : Nat} {o : Binary} (dst : ts[i]? = some o.type)
    (left : ts[j]? = some 0) (right : ts[l]? = some 0) (t p k r w)
    (ok : Clean (exec t ⟨.live k,r,w⟩ (.bin o i j l))) :
    Segment t ts (.bin o i j l) p ⟨.live k,r,w⟩ := by
  cases x : r j <;> cases y : r l <;>
    try simp [Clean,exec,perform,act,evaluate,x,y,fault] at ok
  rename_i a b
  cases eq : compute o a b with
  | none => simp [eq] at ok
  | some n =>
    refine ⟨4,Nat.le_refl _,?_⟩
    have u : locals ts r j = some (.i64 (word a)) := local_read left x
    have v : locals ts r l = some (.i64 (word b)) := local_read right y
    simp only [emit,prepend,List.foldr,walk,image,step,arithmetic eq,read_local u,read_local v,
      exec,perform,act,evaluate,x,y,eq,Option.bind_eq_bind,Option.bind]
    exact set_value dst (candidate t).auxiliary r n p _

end CodecWasm
