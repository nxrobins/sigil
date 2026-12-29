import CodecWasm.Series
import CodecWasm.Layouts

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev callee (t : Tool) := (candidate t).auxiliary
abbrev before (t : Tool) (s : State) (i : Nat) := cut (real t) (entry t).meter s i
abbrev next (t : Tool) (s : State) := Codec.Air.step (real t) false (entry t).meter s
abbrev projectAt (t : Tool) (s : State) := project (entry t).meter (layout t) s

theorem one_block {P} (t : Tool) (s : State) (ready : ∀ i, Ready P (before t s i))
    (final : Ready P (next t s)) (fits : ReturnFits (next t s)) :
    ∃ m ≤ limit t,
      Span (callee t) P m (projectAt t s) (projectAt t (next t s)) ∧
      ∀ i, ∃ j ≤ m, (walk (callee t) j (projectAt t s)).store = memory (before t s i).world := by
  rcases s with ⟨ph,r,w⟩
  cases ph with
  | live i =>
    cases read : (entry t).meter.blocks[i]? with
    | none =>
      have bad := final.2.2
      simp [next,Codec.Air.step,read,Clean,fault] at bad
    | some z =>
      obtain ⟨h,here,types,typ,link,cap⟩ := block_ok (checked t) read
      let s : State := ⟨.live i,r,w⟩
      let u := z.ops.foldl (exec t) s
      have endEq : next t s = finish u z.exit := by
        simp only [next,s,u,Codec.Air.step,read,block,exec]
      rw [endEq] at final fits
      simp only [before,cut,read] at ready
      obtain ⟨m,bound,span,all⟩ := segments t z.ops types h.tail s (P := P) ready
      have tailOk : Ready P u := by
        have full := ready z.ops.length
        rw [List.take_length] at full
        exact full
      have endSpan := single (P := P)
        (exit_sound (callee t) link typ u final.2.2 fits)
        (by rw [project,image_store,image_store]; exact exit_small ..)
        (by rw [image_store]; exact tailOk.1) (by rw [project,image_store]; exact final.1)
      have proj : projectAt t s = image (entry t).meter.slots (codeFor z.ops h.tail) s := by
        simp only [projectAt,project,position,here,s]
      refine ⟨m+exitCost h z.exit,?_,?_⟩
      · unfold cost at cap
        omega
      constructor
      · change Span _ _ _ (projectAt t s) (projectAt t (next t s))
        rw [proj,endEq]
        exact span.join endSpan
      intro q
      obtain ⟨j,le,eq⟩ := all q
      refine ⟨j,by omega,?_⟩
      simp only [before,cut,read]
      change (walk _ j (projectAt t s)).store = _
      rw [proj]
      exact eq
  | _ =>
    refine ⟨0,Nat.zero_le _,⟨rfl,fun j le => ?_⟩,fun i => ⟨0,Nat.zero_le _,rfl⟩⟩
    rw [Nat.eq_zero_of_le_zero le]
    exact final.1

end CodecWasm
