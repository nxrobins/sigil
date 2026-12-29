import TypedCore.Line
import TypedCore.Alignment
import Functional.Wasm.Authority

namespace TypedCore.Loop
open Functional Pilot Wasm.Schedule

def typedHistory (code : Block) (xs : Array UInt8) (b : Nat) : History :=
  fun i => notice (execute code xs b i)

def airHistory (s : Wasm.Subject) (xs : Array UInt8) (b : Nat) : History :=
  fun i => sourceNotice (Wasm.air s xs b i)

theorem same_end (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat)
    (hn : bound xs ≤ n) :
    typedHistory (tool l) xs b n = airHistory (.line l) xs b (Wasm.nAir xs) := by
  have lower := observed (Wasm.air_result (.line l) xs hx b (Wasm.nAir xs) (Nat.le_refl _))
  obtain ⟨v,e⟩ := finishes l xs hx b n hn
  unfold typedHistory airHistory
  rw [e,lower]
  simp only [final,Wasm.expected,Wasm.answer]
  split <;> rfl

theorem no_fault (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat) :
    (execute (tool l) xs b n).control ≠ .fault := by
  intro bad
  have fixed : tick xs (execute (tool l) xs b n) = execute (tool l) xs b n := by
    simp [tick,bad]
  obtain ⟨v,e⟩ := finishes l xs hx b (n + bound xs) (by omega)
  unfold execute at e fixed
  rw [compose,stable xs fixed] at e
  unfold execute at bad
  rw [e,final] at bad
  split at bad <;> contradiction

theorem accounted (l : Layout) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat) :
    let s := execute (tool l) xs b n
    recorded ⟨xs⟩ s.trace ∧ s.fuel + debits s.trace = b := by
  have align := coverage (pair (history (tool l) xs b) (source_history (.line l) xs b)
    (n + bound xs) _ (same_end l xs hx b _ (by omega)))
  obtain ⟨i,_,eq⟩ := align.2.1 n (by omega)
  have h := Wasm.Security.accounted_air (.line l) xs b i
  change recorded ⟨xs⟩ (notice (execute (tool l) xs b n)).events ∧
    (notice (execute (tool l) xs b n)).fuel + debits (notice (execute (tool l) xs b n)).events = b
  dsimp only at eq
  rw [eq]
  exact ⟨h.2,h.1⟩

open Wasm.Spec.Context

def Ordered (code : Block) (s : Wasm.Subject) (xs : Array UInt8) (b k : Nat) : Prop :=
  ∃ j, (limits xs).sum + j + k ≤ 4596834 ∧
    Wasm.Spec.Context.history s xs b j = finalState (Wasm.expected s xs b) ∧
    Six (typedHistory code xs b) (airHistory s xs b)
      (together s xs b (Wasm.Spec.Context.history s xs b)) k (limits xs) j

theorem ordered {code : Block} {s : Wasm.Subject} {xs : Array UInt8} {b k : Nat}
    (hx : xs.size ≤ 4096) (hk : k ≤ bound xs)
    (ends : typedHistory code xs b k = airHistory s xs b (Wasm.nAir xs)) :
    Ordered code s xs b k := by
  obtain ⟨j,small,done,joint⟩ := (schedules s xs hx b).canonical
  exact ⟨j,by unfold bound at hk; omega,done,
    extend (history code xs b) (source_history s xs b) ends joint⟩

def EveryPrefix (code : Block) (s : Wasm.Subject) (xs : Array UInt8) (b stop : Nat) : Prop :=
  let fn := Wasm.body s
  let world := Wasm.Spec.Instantiation.staged fn xs
  ∀ path n, Prefix world (startAt fn xs b) path n →
    ∃ t k, within t (limits xs) ∧ k ≤ stop ∧
      ((¬ ∃ y, Move world (path n) y) → t = limits xs ∧ k = stop) ∧
      Six (typedHistory code xs b) (airHistory s xs b) (together s xs b path) k t n

theorem every {code : Block} {s : Wasm.Subject} {xs : Array UInt8} {b stop : Nat}
    (hx : xs.size ≤ 4096)
    (ends : typedHistory code xs b stop = airHistory s xs b (Wasm.nAir xs)) :
    EveryPrefix code s xs b stop := by
  intro path n pref
  let world := Wasm.Spec.Instantiation.staged (Wasm.body s) xs
  obtain ⟨t,small,last,joint⟩ := (schedules s xs hx b).all path n pref
  have hf := history code xs b
  have ha := source_history s xs b
  by_cases done : ¬ ∃ y, Move world (path n) y
  · have he := last done
    subst t
    exact ⟨_,_,small,Nat.le_refl _,fun _ => ⟨rfl,rfl⟩,extend hf ha ends joint⟩
  obtain ⟨k,hk,e⟩ := (coverage (pair hf ha _ _ ends)).2.2 t.a small.1
  exact ⟨t,k,small,hk,fun p => False.elim (done p),extend hf ha e joint⟩

/-- These are exactly the eight sections used by the theorem. Capture,
    source identity, and all other framing checks remain external. -/
structure Image where
  typed : Wire
  desugared : Wire
  a0 : ByteArray
  a1 : ByteArray
  a2 : ByteArray
  selection : ByteArray
  inner : ByteArray
  outer : ByteArray

def accepts (l : Layout) (m : Image) : Bool :=
  decide (read m.typed = some (tool l) ∧ m.desugared = m.typed) &&
    Wasm.check (.line l) m.a0 m.a1 m.a2 m.selection m.inner m.outer

structure Certified (l : Layout) (m : Image) : Prop where
  typed : m.typed.length ≤ 4096 ∧ parseBody m.typed = some (tool l) ∧
    m.typed = wire (tool l) ∧ m.desugared = m.typed
  air : decode m.a0 = some (lineCode l) ∧ encode (lineCode l) = m.a0.data.toList ∧
    (lineCode l).wf = true ∧ m.a1 = m.a0 ∧
    m.a2.data.toList = Lowering.imageBytes (Lowering.lower (lineCode l))
  target : m.selection.data.toList = Wasm.entry ∧ m.outer.size = 0 ∧
    Wasm.readModule m.inner.data.toList = some (Wasm.body (.line l)) ∧
    Wasm.binary (Wasm.body (.line l)) = m.inner.data.toList ∧
    Wasm.valid (Wasm.body (.line l)) = true
  safe : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b n,
    let s := execute (tool l) xs b n
    s.control ≠ .fault ∧ recorded ⟨xs⟩ s.trace ∧ s.fuel + debits s.trace = b
  result : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b,
    (∀ n, bound xs ≤ n → ∃ v, execute (tool l) xs b n = final xs b v) ∧
    Wasm.unpackResult xs (packed (resultSize xs)) = some (firstLine xs) ∧
    (∀ n, Wasm.nAir xs ≤ n → Meets (lineCode l) xs b n) ∧
    (∀ n, 2 * Wasm.nAir xs ≤ n →
      Wasm.metered (.line l) xs b n = .aligned (Wasm.air (.line l) xs b (Wasm.nAir xs))) ∧
    (∀ n, Wasm.nWasm xs ≤ n → Wasm.wasm (.line l) xs b n = Wasm.answer xs b) ∧
    Ordered (tool l) (.line l) xs b (bound xs) ∧ EveryPrefix (tool l) (.line l) xs b (bound xs)

theorem sound {l : Layout} {m : Image} (ok : accepts l m = true) : Certified l m := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hr,hd⟩,hw⟩ := ok
  obtain ⟨cap,parsed,exactBytes⟩ := read_exact hr
  obtain ⟨val,entry,outer,inner,binary,valid⟩ := Wasm.checked hw
  obtain ⟨a0,a1,_,a2⟩ := Lowering.validated val
  obtain ⟨wf,enc⟩ := decoder_sound a0
  exact ⟨⟨cap,parsed,exactBytes,hd⟩,⟨a0,enc,wf,a1,a2⟩,⟨entry,outer,inner,binary,valid⟩,
    fun xs hx b n => ⟨no_fault l xs hx b n,accounted l xs hx b n⟩,
    fun xs hx b => ⟨finishes l xs hx b,Wasm.unpack_exact xs hx _ (Nat.min_le_right _ _),
      line_correct l xs hx b,Wasm.metered_result (.line l) xs hx b,
      Wasm.wasm_result (.line l) xs hx b,
      ordered hx (Nat.le_refl _) (same_end l xs hx b _ (Nat.le_refl _)),
      every hx (same_end l xs hx b _ (Nat.le_refl _))⟩⟩

end TypedCore.Loop
