import CodecWasm.Segments

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem exitFrame {frame budget k y} (done : complete budget frame = some (k,y))
    (f a p r stack w) :
    walk f k (.called a frame p r stack w) =
      .live p r (.i64 y :: stack) {w with log := .call a.toNat y.toNat :: w.log} := by
  induction budget generalizing frame k with
  | zero => contradiction
  | succ n ih =>
    cases h : reduce frame with
    | none => simp [complete,h] at done
    | some next =>
      cases next with
      | inl v =>
        simp [complete,h] at done
        obtain ⟨rfl,rfl⟩ := done
        simp [walk,step,h]
      | inr q =>
        cases z : complete n q with
        | none => simp [complete,h,z] at done
        | some res =>
          obtain ⟨m,v⟩ := res
          simp [complete,h,z] at done
          obtain ⟨rfl,rfl⟩ := done
          rw [walk,step,h]
          exact ih z

theorem invoke {ts : List Nat} {i j : Nat} (dst : ts[i]? = some 0)
    (src : ts[j]? = some 0) (t p k r w)
    (ok : Clean (exec t ⟨.live k,r,w⟩ (.call i 0 j))) :
    Segment t ts (.call i 0 j) p ⟨.live k,r,w⟩ := by
  cases get : r j with
  | none => simp [Clean,exec,perform,act,get,fault] at ok
  | some a =>
    have h : a < domain t := by
      by_cases valid : a < domain t
      · exact valid
      simp [Clean,exec,perform,act,get,real,checkedCall,valid,fault] at ok
    obtain ⟨m,y,done,bound,result⟩ := returns h
    have small : a < 2^64 := by unfold domain at h; split at h <;> omega
    have realCall : real t a = some (summary t a) := by rw [agree,spec,checkedCall,if_pos h]
    have read : locals ts r j = some (.i64 (word a)) := local_read src get
    refine ⟨(m+1)+2,by change m+1+2 ≤ 147; omega,?_⟩
    simp only [emit,prepend,List.foldr,walk,image,step,read_local read,exec,perform,act,get,realCall]
    let after : PC := ⟨.op (.set i) p.code,p.labels⟩
    change walk _ m.succ (.called (word a) (enter (candidate t).auxiliary (word a))
      after (locals ts r) [] (memory w)) = _
    rw [Nat.succ_eq_add_one,compose,exitFrame done,exactWord small,result]
    have valueOk : y = word (summary t a) := by
      rw [←result,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [valueOk]
    exact set_value dst (candidate t).auxiliary r _ p _

theorem debit (t ts p k r w) : Segment t ts .pay p ⟨.live k,r,w⟩ := by
  refine ⟨2,Nat.le_refl _,?_⟩
  by_cases low : w.credit = 0
  · simp [emit,prepend,walk,image,step,action,exec,perform,act,charge,memory,low] <;> exact ⟨rfl,rfl⟩
  simp [emit,prepend,walk,image,step,action,exec,perform,act,charge,memory,low] <;> exact ⟨rfl,rfl⟩

end CodecWasm
