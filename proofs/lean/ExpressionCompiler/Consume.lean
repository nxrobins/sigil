import ExpressionCompiler.Fetch

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem Next.paid {s u : State} {xs ys i d n out}
    (step : Path s u) (fuel : u.world.fuel+1 = s.world.fuel) (go : Next u xs ys i d n out) :
    Next s xs ys i d (n+1) out := by
  obtain ⟨r,w,last,k,z,c⟩ := go
  exact ⟨r,w,step.trans last,k,z,by omega⟩

theorem use_literal {xs i d ys r w} {x : Word} {tail} (a : Ready xs i d ys r w)
    (more : (bytes xs).drop i = 0 :: (little x ++ tail))
    (hi : i+9 ≤ xs.size) (pay : 20 ≤ w.fuel) :
    Next (live 1 r w) xs ys (i+9) (d+1) 20 (chunk (.lit x)) := by
  have room := a.room
  obtain ⟨u,v,e,t,z,c⟩ := fetch a more (by omega)
  exact Next.paid (n := 19) e c
    (literal (w := v) t.keys z x rfl (by omega) hi (step_drop more) (by omega))

theorem use_one {xs i d ys r w} {x : Byte} {tail} (a : Ready xs i (d+1) ys r w)
    (more : (bytes xs).drop i = x :: tail) (hi : i+1 ≤ xs.size)
    (pay : 1 ≤ w.fuel) (nz : x.toNat ≠ 0) (lo : x.toNat < 3) :
    Next (live 1 r w) xs ys (i+1) (d+1) 1 [66,127,if x.toNat = 1 then 126 else 133] := by
  have room := a.room
  obtain ⟨u,v,e,t,z,c⟩ := fetch a more pay
  rw [dispatch,if_neg nz] at e
  exact Next.paid (n := 0) e c (one_valid (w := v) t z rfl (by omega) lo)

theorem use_two {xs i d ys r w} {x : Byte} {tail} (a : Ready xs i (d+2) ys r w)
    (more : (bytes xs).drop i = x :: tail) (hi : i+1 ≤ xs.size)
    (pay : 1 ≤ w.fuel) (lo : 3 ≤ x.toNat) (endAt : x.toNat ≤ 8) :
    Next (live 1 r w) xs ys (i+1) (d+1) 1 [opcode x.toNat] := by
  have room := a.room
  obtain ⟨u,v,e,t,z,c⟩ := fetch a more pay
  rw [dispatch,if_neg (by omega)] at e
  exact Next.paid (n := 0) e c (two_valid (w := v) t z rfl (by omega) lo endAt)

theorem consume {xs i d ys r w} {op : Token} {tail j} (a : Ready xs i d ys r w)
    (more : (bytes xs).drop i = op.bytes ++ tail) (hi : i+op.bytes.length ≤ xs.size)
    (pay : price op ≤ w.fuel) (ok : advance d op = some j) :
    Next (live 1 r w) xs ys (i+op.bytes.length) j (price op) (chunk op) := by
  match d,op with
  | _,.lit x =>
    simp only [advance,Option.some.injEq] at ok
    subst j
    exact use_literal a more hi pay
  | _+1,.one o =>
    simp only [advance,Option.some.injEq] at ok
    subst j
    cases o <;> exact use_one a more hi pay (by decide) (by decide)
  | _+2,.two o =>
    simp only [advance,Option.some.injEq] at ok
    subst j
    cases o <;> exact use_two a more hi pay (by decide) (by decide)
  | 0,.one _ | 0,.two _ | 1,.two _ => simp [advance] at ok

end ExpressionCompiler
