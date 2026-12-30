import ExpressionWasm.Stamps

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Expressions (bound)
open ExpressionTyped (duration fee steps cap instanceAt terminal limit stabilized)

open BufferWasm (Request expected)
open ExpressionTyped (Capture acceptsAll)
open BufferCore (strip spent)
open ExpressionCompiler (replayHeap)

def check (t : Guest) (c : Capture) (raw : Functional.Wasm.Bytes) :=
  acceptsAll t c && decide (parse raw = some (body t))

theorem check_iff (t c raw) :
    check t c raw = true ↔ acceptsAll t c = true ∧ raw = binary (body t) := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,selected]

theorem invalidate {t c raw} (ok : check t c raw = true) {d other}
    (change : c ≠ d ∨ raw ≠ other) : check t d other = false := by
  obtain ⟨left,rfl⟩ := (check_iff ..).mp ok
  cases h : check t d other with
  | false => rfl
  | true =>
    obtain ⟨right,rfl⟩ := (check_iff ..).mp h
    rcases change with diff|diff
    · rw [ExpressionTyped.unchanged left diff] at right
      contradiction
    contradiction

theorem distinct {t u c d raw} (ok : check t c raw = true) (other : check u d raw = true) :
    t = u ∧ c = d := by
  obtain ⟨left,rfl⟩ := (check_iff ..).mp ok
  obtain ⟨right,eq⟩ := (check_iff ..).mp other
  have same := congrArg List.length eq
  have identical : t = u := by
    cases t <;> cases u <;> first | rfl | exact False.elim ((by decide +kernel : ¬ _) same)
  subst u
  refine ⟨rfl,Classical.byContradiction fun ne => ?_⟩
  rw [ExpressionTyped.unchanged left ne] at right
  contradiction

structure Execution (t : Guest) (xs : Array UInt8) (b : Nat) : Prop where
  aligned : ∀ k, run t xs b (time t xs b k) =
    project (reference t).meter (layout t) (trace t xs b k)
  everyStep : ∀ n, Prefix t xs b n
  first : sync t xs b 0 = (0,0)
  settled : ∀ n, finishTime t xs b ≤ n → sync t xs b n = last t xs b
  forward : ∀ i j, i ≤ j → Earlier (sync t xs b i) (sync t xs b j)
  reverse : ∀ k i l j, Earlier (k,i) (l,j) → stamp t xs b k i ≤ stamp t xs b l j
  cuts : ∀ k i,
    time t xs b k ≤ stamp t xs b k i ∧ stamp t xs b k i ≤ time t xs b (k+1) ∧
    (run t xs b (stamp t xs b k i)).store = memory (cut t xs b k i).world ∧
    (run t xs b (stamp t xs b k i)).store = memory (ExpressionTyped.cut t xs b k i).world
  clock : finishTime t xs b ≤ offset t 0 + scale t * min (fee t xs) b ∧
    finishTime t xs b ≤ maximum t
  live : ∀ n, Running (run t xs b n) ↔ n < finishTime t xs b
  visible : ∀ n ys, observe (run t xs b n) = some ys ↔
    fee t xs ≤ b ∧ finishTime t xs b ≤ n ∧ ys = spec t xs
  done : fee t xs ≤ b → let w := terminalWorld t xs b
    ∃ v, extract (memory w) v = some (spec t xs) ∧
      ExpressionTyped.Direct.checkedAt t xs b (duration t xs b) v w ∧
      w.fuel = b-fee t xs ∧ ∀ n, finishTime t xs b ≤ n →
        run t xs b n = .halt (.returned v) (memory w)
  short : b < fee t xs → let w := terminalWorld t xs b
    let prior := strip (fee t xs-b) (ExpressionTyped.settled t xs).world.log
    w.fuel = 0 ∧ w.log = .refused :: prior ∧ spent prior = b ∧ w.heap = replayHeap xs prior ∧
      ∀ n, run t xs b n = .halt .exhausted (memory w) ↔ finishTime t xs b ≤ n

theorem simulate (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b) : Execution t xs b := by
  refine ⟨fun k => (execution t hx b k).2.1,protected_run t hx b,zero_sync ..,
    fun _ le => settled_sync t hx le,coherent hx b,fun _ _ _ _ h => stamp_order t hx b h,
    ?_,⟨exact_bound t hx b,uniform t hx b⟩,running_iff t hx b,seen t hx b,?_,?_⟩
  · intro k i
    obtain ⟨a,b',c⟩ := stamped t hx b k i
    exact ⟨a,b',c,stamp_typed t hx b k i⟩
  · intro paid w
    have h := outcome t hx b
    dsimp only at h
    rw [if_pos paid] at h
    obtain ⟨v,eq,out,checked,left⟩ := h
    exact ⟨v,out,checked,left,fun _ le => (finite t hx b _ le).trans eq⟩
  · intro low w prior
    have h := outcome t hx b
    dsimp only at h
    rw [if_neg (Nat.not_le_of_lt low)] at h
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,fun n => by
      rw [exhausted t hx];simp [low,w]⟩

structure Evidence (t : Guest) (c : Capture) (raw : Functional.Wasm.Bytes) : Prop where
  typed : ExpressionTyped.Refines t c
  decoded : parse raw = some (body t)
  bytes : raw = binary (body t)
  grammar : Module (body t) raw
  validated : Validated (body t)
  graph : verify (reference t).meter (layout t) (body t) = true
  only : ∀ d other, c ≠ d ∨ raw ≠ other → check t d other = false
  invocation : ∀ q xs b, launch t raw q xs b =
    if q = expected ∧ xs.size ≤ bound then some (machine t xs b) else none
  runs : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b, Execution t xs b

theorem sound {t c raw} (ok : check t c raw = true) : Evidence t c raw := by
  obtain ⟨typed,rfl⟩ := (check_iff ..).mp ok
  exact ⟨ExpressionTyped.verified typed,round_trip _,rfl,module_bytes t,validation (typed_tools t),
    verified t,fun _ _ => invalidate ok,fun q xs b => by simp [launch_iff],fun _ => simulate t⟩

end ExpressionWasm
