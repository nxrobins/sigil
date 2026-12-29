import ExpressionInterpreter.Stack

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def Path (s t : State) : Prop := ∃ n, runAt reader true n s = t

theorem Path.refl (s) : Path s s := ⟨0,rfl⟩

theorem Path.single {s t} (h : tick reader true s = t) : Path s t := ⟨1,h⟩

theorem Path.trans {s t u} (h : Path s t) (k : Path t u) : Path s u := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,run_more ..⟩

structure Keys (xs : Array UInt8) (r : Regs) (i p : Nat) : Prop where
  b : r 0 = some (word base)
  n : r 1 = some (word xs.size)
  a : r 2 = some (word (ptr xs))
  bad : r 7 = some (failureWord xs)
  lo : r 11 = some (word (bottom xs))
  sp : r 13 = some (word p)
  pos : r 14 = some (word i)

structure Ready (xs : Array UInt8) (i : Nat) (s : List Word) (r : Regs) (w : World) : Prop where
  keys : Keys xs r i (top xs s)
  mem : Stack xs w.heap (imageOf s)
  used : (imageOf s).length ≤ i

theorem begin_run {xs : Array UInt8} (small : xs.size ≤ bound) (b) :
    ∃ r, Path (start xs b) (live 1 r (placed .interpreter xs b)) ∧
      Ready xs 0 [] r (placed .interpreter xs b) := by
  obtain ⟨r,h,k⟩ := installed .interpreter small b
  have e : r 11 = some (word (bottom xs)) := by
    rw [bottom,←plus];exact k.payload.1
  exact ⟨r,.single h,⟨k.basePtr,k.len,k.result,k.fail,e,k.payload.2.trans e,k.index⟩,
    setup small b,Nat.le_refl 0⟩

def Returns (s : State) (ys : Bytes) :=
  ∃ t, Path s t ∧ t.world.fuel = 0 ∧ readBack t = some ys

theorem Returns.before {s t a} (p : Path s t) (ok : Returns t a) : Returns s a := by
  obtain ⟨u,k,f,e⟩ := ok
  exact ⟨u,p.trans k,f,e⟩

theorem error {xs r i p pc} {w : World} {ys}
    (z : Stack xs w.heap ys) (k : Keys xs r i p) (paid : w.fuel = 0)
    (last : reader.blocks[pc]? = some ⟨[],.ret 7⟩) : Returns (live pc r w) bad := by
  have small := z.small
  refine ⟨⟨.done (failureWord xs),r,w.send (failureWord xs)⟩,.single ?_,paid,?_⟩
  · simp [tick,live,last,unitStep,finish,k.bad]
  exact extract (n := 1) (p := ptr xs) (by unfold ptr base;unfold bound at small;omega) rfl z.errorByte


-- A successful token has a specific residual cost after its tag test.
def Next (s : State) (xs : Array UInt8) (i : Nat) (out : List Word) (cost : Nat) :=
  ∃ r w, Path s (live 1 r w) ∧ Keys xs r i (top xs out) ∧
    Stack xs w.heap (imageOf out) ∧ w.fuel+cost = s.world.fuel

theorem Next.paid {s u : State} {xs i out n}
    (step : Path s u) (fuel : u.world.fuel+1 = s.world.fuel) (go : Next u xs i out n) :
    Next s xs i out (n+1) := by
  obtain ⟨r,w,last,k,z,c⟩ := go
  exact ⟨r,w,step.trans last,k,z,by omega⟩

end ExpressionInterpreter
