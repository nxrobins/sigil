import ExpressionInterpreter.Dispatch

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def unary : Unary → Byte | .neg => 1 | .complement => 2

def binary : Binary → Byte
  | .add => 3
  | .sub => 4
  | .mul => 5
  | .band => 6
  | .bor => 7
  | .xor => 8

def result : Binary → Word → Word → Word
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .mul,x,y => x*y
  | .band,x,y => x &&& y
  | .bor,x,y => x ||| y
  | .xor,x,y => (x ||| y) - (x &&& y)

theorem action {xs r i p x y} (op : Binary)
    (a : Args xs r i p (binary op).toNat x y) (w : World) :
    ∃ u, tick reader true (live (route (binary op).toNat) r w) =
      live 20 u w ∧ Keys xs u i p ∧ u 41 = some (result op x y) := by
  have k := a.keys
  cases op
  · change ∃ u, unitStep _ true reader27 = _ ∧ _
    air_step [reader27,a.left,a.right]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩
  · change ∃ u, unitStep _ true reader29 = _ ∧ _
    air_step [reader29,a.left,a.right]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩
  · change ∃ u, unitStep _ true reader31 = _ ∧ _
    air_step [reader31,a.left,a.right]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩
  · change ∃ u, unitStep _ true reader33 = _ ∧ _
    air_step [reader33,a.left,a.right]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩
  · change ∃ u, unitStep _ true reader35 = _ ∧ _
    air_step [reader35,a.left,a.right]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩
  · change ∃ u, unitStep _ true reader37 = _ ∧ _
    air_step [reader37,a.left,a.right]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩

theorem negate {xs i p r tag y} (k : Keys xs r i p) (w : World)
    (code : r 16 = some (word tag)) (a : r 33 = some y) :
    ∃ u, tick reader true (live 18 r w) =
      live 20 u w ∧ Keys xs u i p ∧ u 41 = some (1-word tag-y) := by
  change ∃ u, unitStep _ true reader18 = _ ∧ _
  air_step [reader18,code,a]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩

theorem take_one {xs r i y s w tail} (op : Unary) (a : Ready xs i (y::s) r w)
    (head : (bytes xs).drop i = unary op :: tail)
    (hi : i+1 ≤ xs.size) (pay : 19 ≤ w.fuel) :
    Next (live 1 r w) xs (i+1) ((1-word (unary op).toNat-y)::s) 19 := by
  have room := a.used
  have nz : dispatch (unary op) = 5 := by cases op <;> rfl
  have small : (unary op).toNat < 3 := by cases op <;> decide
  obtain ⟨u,v,e,k,tag,m,c⟩ := fetch a head (by omega)
  rw [nz] at e
  obtain ⟨b,q,f,l,t,z,mem,d⟩ := start_right (w := v) k m (by omega) tag (by omega) (by omega)
  rw [if_pos small] at f
  obtain ⟨h,g,j,res⟩ := negate l q t z
  simp only [footprint,List.length_cons] at room
  obtain ⟨r',w',path,key,stack,cost⟩ := push_word (w := q) j mem res
    (by rw [footprint];omega) (by omega)
  change w'.fuel+9 = q.fuel at cost
  exact ⟨_,_,e.trans (f.trans ((Path.single g).trans path)),key,stack,
    show w'.fuel+19 = w.fuel by omega⟩

theorem take_two {xs r i y x s w tail} (op : Binary) (a : Ready xs i (y::x::s) r w)
    (head : (bytes xs).drop i = binary op :: tail)
    (hi : i+1 ≤ xs.size) (pay : 28 ≤ w.fuel) :
    Next (live 1 r w) xs (i+1) (result op x y::s) 28 := by
  have room := a.used
  have nz : dispatch (binary op) = 5 := by cases op <;> rfl
  have size : 3 ≤ (binary op).toNat ∧ (binary op).toNat ≤ 65536 := by cases op <;> decide
  obtain ⟨u,v,e,k,tag,m,c⟩ := fetch a head (by omega)
  rw [nz] at e
  obtain ⟨b,q,f,l,t,z,mem,d⟩ := start_right (w := v) k m (by omega) tag size.2 (by omega)
  rw [if_neg (by omega)] at f
  simp only [footprint,List.length_cons] at room
  obtain ⟨h,j,g,key,code,right,left,stk,cost⟩ := start_left (w := q) l mem
    (by rw [footprint,List.length_cons];omega) t z (by omega)
  obtain ⟨r',step,args⟩ := branch ⟨key,code,size.2,right,left⟩ j
  obtain ⟨r'',act,last,res⟩ := action op args j
  obtain ⟨_,w',path,keys,stack,used⟩ := push_word (w := j) last stk res
    (by rw [footprint];omega) (by omega)
  change w'.fuel+9 = j.fuel at used
  exact ⟨_,_,e.trans (f.trans (g.trans (step.trans ((Path.single act).trans path)))),keys,stack,
    show w'.fuel+28 = w.fuel by omega⟩

end ExpressionInterpreter
