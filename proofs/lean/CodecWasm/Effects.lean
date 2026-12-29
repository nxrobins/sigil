import CodecWasm.Apply

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def Space (w : Codec.Air.Store) := w.base ≤ 65536 ∧
  ∀ ys, w.output = some ys → w.base+ys.size ≤ 65536

theorem load {ts : List Nat} {i j : Nat} (dst : ts[i]? = some 0) (src : ts[j]? = some 0)
    (t p k r w) (space : Space w) (ok : Clean (exec t ⟨.live k,r,w⟩ (.load i j))) :
    Segment t ts (.load i j) p ⟨.live k,r,w⟩ := by
  cases get : r j with
  | none => simp [Clean,exec,perform,act,get,fault] at ok
  | some a =>
    by_cases lo : a ≥ 1024
    · cases mem : w.input[a-1024]? with
      | none => simp [Clean,exec,perform,act,get,lo,mem,fault] at ok
      | some v =>
        have fit : a < 65536 := by
          have h := (Array.getElem?_eq_some_iff.mp mem).choose
          have upper := space.1
          unfold Codec.Air.Store.base at upper
          omega
        have read : locals ts r j = some (.i64 (word a)) := local_read src get
        obtain ⟨pageOk,store⟩ := load_page (w := w) lo mem
        refine ⟨5,Nat.le_refl _,?_⟩
        simp only [emit,prepend,List.foldr,walk,image,step,action,read,exec,perform,act,get,
          if_pos lo,mem,narrow (Nat.le_of_lt fit),if_pos fit,pageOk,store,widen (show v.val ≤ 65536 by omega)]
        exact set_value dst (candidate t).auxiliary r v.val p _
    simp [Clean,exec,perform,act,get,lo,fault] at ok

theorem store {ts : List Nat} {i j : Nat} (ptr : ts[i]? = some 0) (src : ts[j]? = some 0)
    (t p k r w) (space : Space w) (ok : Clean (exec t ⟨.live k,r,w⟩ (.store i j))) :
    Segment t ts (.store i j) p ⟨.live k,r,w⟩ := by
  cases x : r i <;> cases y : r j <;> cases buf : w.output <;>
    try simp [Clean,exec,perform,act,x,y,buf,fault] at ok
  rename_i a v ys
  have write : w.base ≤ a ∧ a-w.base < ys.size ∧ v < 256 := by
    by_cases h : w.base ≤ a ∧ a-w.base < ys.size ∧ v < 256
    · exact h
    simp [h] at ok
  have fit : a < 65536 := by have := space.2 _ buf; omega
  have u : locals ts r i = some (.i64 (word a)) := local_read ptr x
  have z : locals ts r j = some (.i64 (word v)) := local_read src y
  refine ⟨4,Nat.le_refl _,?_⟩
  simp only [emit,prepend,List.foldr,walk,image,step,action,u,z,exec,perform,act,x,y,buf,
    if_pos write,narrow (Nat.le_of_lt fit),if_pos fit,exactWord (show v < 2^64 by omega),
    store_page buf write.1 write.2.1]

theorem allocate {ts : List Nat} {i j : Nat} (dst : ts[i]? = some 0) (src : ts[j]? = some 0)
    (t p k r w) (ok : Clean (exec t ⟨.live k,r,w⟩ (.alloc i j))) :
    Segment t ts (.alloc i j) p ⟨.live k,r,w⟩ := by
  cases get : r j <;> cases buf : w.output <;> try simp [Clean,exec,perform,act,get,buf,fault] at ok
  rename_i n
  have space : w.base+n ≤ 65536 := by
    by_cases h : w.base+n ≤ 65536
    · exact h
    simp [h] at ok
  have u : locals ts r j = some (.i64 (word n)) := local_read src get
  have bump : (memory w).bump = w.base := by simp [memory,buf]
  have enough : n < 2^31 ∧ (memory w).bump+n ≤ 65536 := by omega
  refine ⟨5,Nat.le_refl _,?_⟩
  simp only [emit,prepend,List.foldr,walk,image,step,action,u,exec,perform,act,get,buf,
    if_pos space,narrow (show n ≤ 65536 by omega),if_pos enough,alloc_page buf]
  rw [bump,widen (by omega)]
  exact set_value dst (candidate t).auxiliary r _ p _

end CodecWasm
