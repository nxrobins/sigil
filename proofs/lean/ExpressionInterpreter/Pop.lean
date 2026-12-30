import ExpressionInterpreter.Path

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Three loops reconstruct a word, with different physical registers.
inductive Kind where
  | right | left | answer
deriving DecidableEq

def Kind.enter : Kind → Nat
  | .right => 14 | .left => 23 | .answer => 42

def Kind.test : Kind → Nat
  | .right => 15 | .left => 24 | .answer => 44

def Kind.body : Kind → Nat
  | .right => 16 | .left => 25 | .answer => 45

def Kind.exit : Kind → Nat
  | .right => 17 | .left => 26 | .answer => 46

def Kind.limit : Kind → Nat
  | .right => 34 | .left => 48 | .answer => 11

def Kind.acc : Kind → Nat
  | .right => 33 | .left => 47 | .answer => 80

structure Keep (t : Kind) (a b : Regs) : Prop where
  tag : b 16 = a 16
  right : t = .left → b 33 = a 33

theorem Keep.trans {t a b c} (u : Keep t a b) (v : Keep t b c) : Keep t a c :=
  ⟨v.tag.trans u.tag,fun h => (v.right h).trans (u.right h)⟩

theorem init_pop {xs r i p} (t : Kind) (k : Keys xs r i (p+8)) (w : World)
    (last : t = .answer → p = bottom xs) :
    ∃ u, tick reader true (live t.enter r w) = live t.test u w ∧
      Keys xs u i (p+8) ∧ Keep t r u ∧ u t.limit = some (word p) ∧ u t.acc = some 0 := by
  have back : word (p+8) - 8 = word p := by
    rw [←plus,show word 8 = 8 from rfl,BitVec.add_sub_cancel]
  cases t with
  | right =>
    change ∃ u, unitStep _ true reader14 = _ ∧ _
    air_step [reader14,k.sp,back]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,⟨rfl,by simp⟩,rfl,rfl⟩
  | left =>
    change ∃ u, unitStep _ true reader23 = _ ∧ _
    air_step [reader23,k.sp,back]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,⟨rfl,fun _ => rfl⟩,rfl,rfl⟩
  | answer =>
    have eq : tick reader true (live Kind.answer.enter r w) = unitStep (live 42 r w) true reader42 := rfl
    simp only [eq]
    air_step [reader42]
    rw [last rfl] at k ⊢
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,⟨rfl,by simp⟩,k.lo,rfl⟩

theorem pop_test {xs r i p q} {w : World} {x : Word}
    (t : Kind) (k : Keys xs r i q) (lim : r t.limit = some (word p))
    (a : r t.acc = some x) (hi : q ≤ 65536) (lo : p ≤ q) (pay : w.fuel ≠ 0) :
    ∃ u, tick reader true (live t.test r w) =
      live (if p < q then t.body else t.exit) u w.pay ∧ Keys xs u i q ∧
      Keep t r u ∧ u t.limit = some (word p) ∧ u t.acc = some x := by
  cases t with
  | right =>
    change r 34 = _ at lim
    have br := less (by omega : p ≤ 65536) hi 16 17
    change ∃ u, unitStep _ true reader15 = _ ∧ _
    air_step [reader15,k.sp,lim,if_neg pay,br]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,⟨rfl,by simp⟩,lim,a⟩
  | left =>
    change r 48 = _ at lim
    have br := less (by omega : p ≤ 65536) hi 25 26
    change ∃ u, unitStep _ true reader24 = _ ∧ _
    air_step [reader24,k.sp,lim,if_neg pay,br]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,⟨rfl,fun _ => rfl⟩,lim,a⟩
  | answer =>
    change r 11 = _ at lim
    have br := less (by omega : p ≤ 65536) hi 45 46
    change ∃ u, unitStep _ true reader44 = _ ∧ _
    air_step [reader44,k.sp,lim,if_neg pay,br]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,⟨rfl,fun _ => rfl⟩,lim,a⟩

end ExpressionInterpreter
