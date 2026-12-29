import ExpressionCompiler.Consume
import ExpressionCompiler.Header

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem finish_empty {xs i d ys r w} (a : Ready xs i d ys r w)
    (endAt : i = xs.size) (paid : w.fuel = 1) : Returns (live 1 r w) (resume [] d ys) := by
  have depth := a.depth
  have room := a.room
  have small : xs.size ≤ 4096 := a.buffer.small
  obtain ⟨t,e,k⟩ := a.keys.loop (w := w) small (by omega) (by omega)
  rw [if_neg (by omega)] at e
  rw [last]
  exact Returns.before (.single e) (stop (w := w.pay) k a.buffer rfl (by omega)
    (by omega) (show w.fuel-1 = 0 by omega))

-- The input and a separate structural clock decrease together.
-- Exactly the proposed cooperative budget is available at each cut.
theorem loop (n : Nat) {xs i d ys r w} (a : Ready xs i d ys r w) (bs : Bytes)
    (suffix : (bytes xs).drop i = bs) (len : i+bs.length = xs.size)
    (space : bs.length ≤ n) (pay : w.fuel = bill n bs d) :
    Returns (live 1 r w) (resume bs d ys) := by
  induction n generalizing i d ys r w bs with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero space)
    rw [eq] at len pay ⊢
    exact finish_empty a len pay
  | succ n ih =>
    match bs with
    | [] => exact finish_empty a len pay
    | x::bs =>
      rcases classify x bs with h|⟨op,tail,e⟩
      · rw [bill,broken h] at pay
        rw [refusal h]
        exact bad_head a h suffix len pay
      rw [e,bill,head_ok] at pay
      rw [e] at suffix len space ⊢
      rw [List.length_append] at len space
      dsimp only at pay
      cases ok : advance d op with
      | none =>
        rw [ok] at pay
        rw [reject_arity ok]
        exact missing a suffix ok pay
      | some j =>
        rw [ok] at pay
        change w.fuel = price op + bill n tail j at pay
        obtain ⟨u,v,path,key,buf,cost⟩ := consume a suffix (by omega) (by omega) ok
        change v.fuel + price op = w.fuel at cost
        have pos := token_size op
        have h := (widths op).1
        have dep := depth_le ok
        have depth := a.depth
        have room := a.room
        have next : Ready xs (i+op.bytes.length) j (ys++chunk op) u v :=
          ⟨key,buf,by omega,by rw [List.length_append];omega⟩
        have rest : (bytes xs).drop (i+op.bytes.length) = tail := by
          rw [←List.drop_drop,suffix,List.drop_left]
        rw [resume_more ok]
        exact Returns.before path (ih next tail rest (by omega) (by omega) (by omega))

theorem exact_run {xs : Array UInt8} (h : xs.size ≤ bound) :
    Returns (start xs (fee (bytes xs))) (compile (bytes xs)) := by
  obtain ⟨r,e,k⟩ := begin_run h (fee (bytes xs))
  rw [←original]
  exact Returns.before e (loop (bytes xs).length ⟨k,setup h _,by decide,by decide⟩
    (bytes xs) rfl (by simp [bytes]) (Nat.le_refl _) rfl)

theorem all_inputs {xs : Array UInt8} (h : xs.size ≤ bound) :
    Instance .compiler xs (fee (bytes xs)) (clock .compiler (fee (bytes xs))) := by
  obtain ⟨s,⟨n,e⟩,fuel,out⟩ := exact_run h
  let b := fee (bytes xs)
  have endAt : trace .compiler xs b n = s := by rw [trace,meter_run];exact e
  have done := stops out
  have stableAt := done_later (g := .compiler) (xs := xs) (b := b)
    (n := n) (by rw [endAt];exact done) (clock .compiler b)
  have finishAt := bounded .compiler xs b (clock .compiler b) (Nat.le_refl _)
  rw [Nat.add_comm,done_later (g := .compiler) (n := clock .compiler b)
    (xs := xs) (b := b) finishAt,endAt] at stableAt
  apply confirmed
  unfold confirms
  exact decide_eq_true ⟨h,by rw [stableAt];exact fuel,by rw [stableAt];exact out⟩

end ExpressionCompiler
