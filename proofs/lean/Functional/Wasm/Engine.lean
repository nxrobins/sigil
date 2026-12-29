import Functional.Wasm.Output

namespace Functional.Wasm

/-- Profile v1 uses the Wasmtime 47 Cranelift default operator strategy.
    A positive charge here represents a reduction in available engine fuel.
    The cooperative host counter is a separate component of Config. -/
def limit : Nat := 10000000000

def costOf : Control → Nat
  | .live (.op .ret _) .. => 0
  | .live (.op ..) .. | .live (.cond ..) .. => 1
  | _ => 0

structure Meter where
  saved : Nat     -- visible to the host
  flushed : Nat     -- cumulative charge at the last flush
  pending : Nat   -- charge since the last flush
deriving Repr

def Meter.total (m : Meter) := m.flushed + m.pending

def flush : Control → Bool
  | .live (.cond ..) .. | .live (.loop ..) .. | .live .stop .. => true
  | .live (.op (.br _) _) .. | .live (.op (.brIf _) _) .. => true
  | _ => false

def save : Control → Bool
  | .live (.op (.call _) _) .. | .live (.op .ret _) .. => true
  | _ => false

def loopCheck : Control → Bool
  | .live (.loop ..) .. => true
  | _ => false

/-- A branch back to a loop re-enters the loop operator (cost zero).
    A call saves fuel before entry. The sole permitted host operation
    leaves engine fuel unchanged, so reloading it is the identity. -/
def charge (m : Meter) (pc : Control) : Meter :=
  let next := m.total + costOf pc
  if save pc then ⟨next,next,0⟩
  else if flush pc then ⟨m.saved,next,0⟩
  else {m with pending := m.pending + costOf pc}

theorem charged (m : Meter) (pc : Control) :
    (charge m pc).total = m.total + costOf pc ∧ costOf pc ≤ 1 := by
  constructor
  · simp only [charge, Meter.total]
    split <;> simp [Nat.add_assoc] <;> split <;> simp
  · unfold costOf
    split <;> decide

theorem saved (m : Meter) (pc : Control) (h : save pc = true) :
    (charge m pc).saved = (charge m pc).total := by
  simp [charge, h, Meter.total]

/-- None specifically means an engine fuel refusal. A cooperative refusal
    remains a normal modeled terminal state (.halt .exhausted). -/
def engine (xs : Array UInt8) : Nat → Config → Meter → Option (Config × Meter)
  | 0, c, m => some (c,m)
  | n+1, c, m =>
    let next := charge m c.pc
    if loopCheck c.pc && next.flushed ≥ limit then none
    else engine xs n (step xs c) next

def launch (xs : Array UInt8) (b : Body) (budget n : Nat) : Option (Config × Meter) :=
  let entryCharge := 1
  if entryCharge ≥ limit then none
  else engine xs n (start b xs budget) ⟨0, entryCharge, 0⟩

theorem engine_bound (xs : Array UInt8) (n : Nat) (c : Config) (m : Meter)
    (h : m.total + n < limit) :
    ∃ t, engine xs n c m = some (walk xs n c,t) ∧ t.total ≤ m.total + n := by
  induction n generalizing c m with
  | zero => exact ⟨m,rfl,Nat.le_refl _⟩
  | succ n ih =>
    have hc := charged m c.pc
    have ht : (charge m c.pc).total + n < limit := by omega
    have hl : ¬(charge m c.pc).flushed ≥ limit := by
      unfold Meter.total at ht
      omega
    obtain ⟨t,he,hb⟩ := ih (step xs c) (charge m c.pc) ht
    refine ⟨t, ?_, by omega⟩
    simpa [engine,hl,walk] using he

theorem launch_bound (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget n : Nat) (hn : n ≤ nWasm xs) :
    ∃ t, launch xs (body s) budget n = some (wasm s xs budget n,t) ∧
      t.total ≤ 1+n ∧ 1+n ≤ 196657 ∧ 196657 < limit := by
  unfold nWasm at hn
  have bound : 1+n ≤ 196657 := by omega
  have cap : 196657 < limit := by decide
  obtain ⟨t,he,hb⟩ := engine_bound xs n (start (body s) xs budget) ⟨0,1,0⟩
    (show 1+n < limit by omega)
  exact ⟨t,he,hb,bound,cap⟩

theorem validated_launch {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget : Nat) :
    ∃ fn w t, readModule inner.data.toList = some fn ∧
      launch xs fn budget (nWasm xs) = some (w,t) ∧ t.total ≤ 196657 ∧
      fulfilled s xs budget w ∧ w = expected s xs budget := by
  obtain ⟨fn,hd,hf⟩ := validated_output h xs hx budget (nWasm xs) (Nat.le_refl _)
  have he := (checked h).2.2.2.1
  rw [he] at hd
  cases hd
  obtain ⟨t,ht,hb,hc,_⟩ := launch_bound s xs hx budget (nWasm xs) (Nat.le_refl _)
  exact ⟨body s, wasm s xs budget (nWasm xs), t, he, ht, Nat.le_trans hb hc, hf,
    wasm_result s xs hx budget _ (Nat.le_refl _)⟩

end Functional.Wasm
