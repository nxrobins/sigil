import BufferWasm.Invocation

namespace BufferWasm
open BufferCore
open Functional.Wasm (Bytes)

-- An advisory proposition over one capture. There is no policy, v9,
-- launch, authorization or signed-record entry point in this checker.
def checkWasm (t : Tool) (raw : Bytes) : Bool :=
  match parse raw with
  | none => false
  | some b => valid b && verify t.program.meter (layout t) b && decide (b = body t)

def check (t : Tool) (c : BufferTyped.Capture) (raw : Bytes) : Bool :=
  checkWasm t raw && BufferTyped.matchesCapture t c

theorem selected {t c raw} (ok : check t c raw = true) :
    BufferTyped.matchesCapture t c = true ∧ parse raw = some (body t) ∧
      raw = binary (body t) ∧ Module (body t) raw ∧ Validated (body t) ∧
      verify t.program.meter (layout t) (body t) = true := by
  obtain ⟨parsed,typed⟩ := Bool.and_eq_true_iff.mp ok
  cases eq : parse raw with
  | none => simp [checkWasm,eq] at parsed
  | some b =>
    simp only [checkWasm,eq,Bool.and_eq_true,decide_eq_true_eq] at parsed
    obtain ⟨⟨validity,linked⟩,rfl⟩ := parsed
    have same := (parse_exact eq).2.symm
    exact ⟨typed,rfl,same,by rw [same]; exact module_bytes _,validation validity,linked⟩

theorem only_bytes {t c raw other} (ok : check t c raw = true) (diff : other ≠ raw) :
    check t c other = false := by
  cases h : check t c other with
  | false => rfl
  | true => exact False.elim (diff ((selected h).2.2.1.trans (selected ok).2.2.1.symm))

theorem unique {x y a b u v} (l : check x a u = true) (r : check y b v = true)
    (same : a.air = b.air) : x = y ∧ a = b ∧ u = v := by
  obtain ⟨rfl,rfl⟩ := BufferTyped.unambiguous (selected l).1 (selected r).1 same
  exact ⟨rfl,rfl,(selected l).2.2.1.trans (selected r).2.2.1.symm⟩

def Contract (t : Tool) (xs : Array UInt8) (b : Nat) (z : Result) (w : Store) : Prop :=
  if t.cost xs ≤ b then
    ∃ v, z = .returned v ∧ extract w v = some (t.answer xs) ∧
      v.toNat = 4294967296 * t.ptr xs + xs.size ∧ w.credit + t.cost xs = b ∧
      w.bump = t.ptr xs + xs.size ∧ w.bump ≤ 10240
  else
    z = .exhausted ∧ w.credit = 0 ∧
      w.log = .refused :: strip (t.cost xs-b) (finalWorld t xs (t.cost xs)).log ∧
      replay xs b w.log = some (finalWorld t xs b)

theorem outcome {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096)
    (b : Nat) : Contract t xs b (finalResult t xs b) (memory (finalWorld t xs b)) := by
  have h := air.execution xs hx b (t.clock xs) (Nat.le_refl _)
  dsimp only at h
  unfold Contract finalResult finalWorld stateAt
  by_cases paid : t.cost xs ≤ b
  · rw [if_pos paid] at h ⊢
    obtain ⟨v,_,out,word,credit,cap,limit⟩ := h
    have same : v = packed (t.ptr xs) xs.size :=
      BitVec.eq_of_toNat_eq (word.trans (packed_exact (by omega) hx).symm)
    exact ⟨v,by rw [if_pos paid,same],extract_ok out,word,credit,cap,limit⟩
  · rw [if_neg paid] at h ⊢
    have low := (air.result xs hx b).2 (t.clock xs) (Nat.le_refl _)
    dsimp only at low
    rw [if_neg paid] at low
    refine ⟨if_neg paid,h.2.1,?_,?_⟩
    · simp only [memory,meter_agrees]; exact low.2.2
    · simp only [memory,meter_agrees]; exact recover ((air.result xs hx b).1 _).2.1

structure Execution (t : Tool) (xs : Array UInt8) (b : Nat) (v : VM) : Prop where
  aligned : ∀ k, time t xs b k ≤ 96*k ∧
    walk (time t xs b k) v = project t.program.meter (layout t) (stateAt t xs b k)
  cuts : ∀ k i, ∃ u, time t xs b k ≤ u ∧ u ≤ time t xs b (k+1) ∧
    (walk u v).store = memory (cut t xs b k i).world
  prefixes : ∀ n, Witness t xs b (walk n v).store
  history : ∀ i j, i ≤ j → ∃ more, more ++ (walk i v).store.log = (walk j v).store.log
  imports : ∀ n j k ls r stack w,
    walk n v = .live ⟨.op (.call j) k,ls⟩ r stack w → j = 0 ∨ j = 4
  safe : ∀ n w, walk n v ≠ .halt .trap w ∧ ∀ j, walk n v ≠ .halt (.forbidden j) w
  halts : ∀ n z w, walk n v = .halt z w → Contract t xs b z w
  bound : time t xs b (t.clock xs) ≤ 3048096
  complete : ∀ n, time t xs b (t.clock xs) ≤ n →
    walk n v = .halt (finalResult t xs b) (memory (finalWorld t xs b))

theorem simulate {t s} (air : Claims t s) {xs : Array UInt8} (hx : xs.size ≤ 4096) (b) :
    Execution t xs b (machine t xs b) := by
  refine ⟨fun k => ⟨(execution air hx b k).1,(execution air hx b k).2.1⟩,
    reverse_cut air hx b,protected_prefix air hx b,ordered _,
    fun _ _ _ _ _ _ _ h => calls air hx h,no_trap air hx b,?_,?_,finite air hx b⟩
  · intro n z w h
    obtain ⟨rfl,rfl⟩ := unique_halt air hx h
    exact outcome air hx b
  · have max := (bounds t xs hx).2.2.2
    have cap := (execution air hx b (t.clock xs)).1
    omega

def modelCall (t : Tool) (c : BufferTyped.Capture) (raw : Bytes) (q : Request)
    (xs : Array UInt8) (b : Nat) : Option VM :=
  if check t c raw then launch raw q xs b else none

theorem call_exact (t c raw q xs b) :
    modelCall t c raw q xs b =
      if check t c raw ∧ q = expected ∧ xs.size ≤ 4096 then some (machine t xs b) else none := by
  cases ok : check t c raw with
  | false => simp [modelCall,ok]
  | true => simp only [modelCall,ok,↓reduceIte,true_and,launch_exact (selected ok).2.1]

structure Evidence (t : Tool) (c : BufferTyped.Capture) (raw : Bytes) : Prop where
  stages : BufferTyped.Evidence t c
  parsed : parse raw = some (body t)
  exactBytes : raw = binary (body t)
  grammar : Module (body t) raw
  typing : Validated (body t)
  graph : verify t.program.meter (layout t) (body t) = true
  invocation : ∀ q xs b, modelCall t c raw q xs b =
    if q = expected ∧ xs.size ≤ 4096 then some (machine t xs b) else none
  runs : ∀ d, parse raw = some d → ∀ xs : Array UInt8, xs.size ≤ 4096 →
    ∀ b, Execution t xs b (beginAt d xs b)

theorem sound {t c raw} (ok : check t c raw = true) : Evidence t c raw := by
  obtain ⟨typed,parsed,exactBytes,grammar,typing,graph⟩ := selected ok
  have ev := BufferTyped.sound typed
  refine ⟨ev,parsed,exactBytes,grammar,typing,graph,?_,?_⟩
  · intro q xs b; simp only [call_exact,ok,true_and]
  intro d hd xs hx b
  have eq := Option.some.inj (hd.symm.trans parsed)
  rw [eq]
  exact simulate ev.air hx b

end BufferWasm
