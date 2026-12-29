import WorkerSend.Couple

namespace WorkerSend
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open WorkerStartup

/-- The visible control fields at Write. Equality here does not hide
    lengths or identify the actual response bytes. -/
def shape (s : Writer) := (s.rest.length,s.accepted.length,s.phase)

theorem shape_step {a b : Writer} (eq : shape a = shape b) (e : Event) :
    shape (step a e) = shape (step b e) := by
  obtain ⟨len,size,phase⟩ := Prod.mk.inj eq |>.imp_right (fun h => Prod.mk.inj h)
  have empty : a.rest = [] ↔ b.rest = [] := by
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,len]
  cases e <;> simp only [step,empty,len,phase] <;>
    split_ifs <;> simp_all [shape,fail]

theorem shape_all {a b : Writer} (eq : shape a = shape b) (es) :
    shape (applyAll a es) = shape (applyAll b es) := by
  induction es generalizing a b with
  | nil => exact eq
  | cons e es ih => exact ih (shape_step eq e)

theorem equal_size {a b : Bytes} (eq : a.length = b.length) (es) :
    shape (send a es) = shape (send b es) :=
  shape_all (by simp [start,shape,eq]) _

theorem control_fields {a b : Writer} (eq : shape a = shape b) (f k n) :
    (visible a n).length = (visible b n).length ∧
    observe f k a = observe f k b := by
  simp only [shape,Prod.mk.injEq] at eq
  obtain ⟨_,size,phase⟩ := eq
  simp only [visible,phase]
  split <;> cases k <;> simp [size,observe,waited,phase]

/-- Keep deadline and I/O failures distinct. A receive exposes length.
    Retain every modeled query, cleanup event and final clock check. -/
def erase (x : EndState) :=
  let result : Option (Option Nat) := match x.outcome with
    | .failed => none
    | .deadline => some none
    | .received bs => some (some bs.length)
  (result,x.queries,x.cleanup,x.clock)

theorem poll_equal (os f) {a b : Bytes} (eq : a.length = b.length) (running) :
    erase (poll os f a running) = erase (poll os f b running) := by
  induction running with
  | nil =>
    simp only [poll,terminal]
    split_ifs <;> simp [erase,eq]
  | cons tick rest ih =>
    obtain ⟨n,t⟩ := tick
    simp only [poll]
    split
    · simpa [erase,pending] using ih
    · rfl

/-- A coupled control schedule can be compared even for a nonzero
    child with partial data or a terminal poll error. Both drains have
    observed EOF. Their packet boundaries and retry counts may differ. -/
theorem public_end {a b : Bytes} (eq : a.length = b.length) (es n)
    {l r first second}
    (left : Drains (send a es) n l first)
    (right : Drains (send b es) n r second) (os f k) :
    erase (parent os f k (send a es) first) =
      erase (parent os f k (send b es) second) := by
  obtain ⟨h1,t1⟩ := drained left
  obtain ⟨h2,t2⟩ := drained right
  obtain ⟨size,wait⟩ := control_fields (equal_size eq es) f k n
  simp only [parent,WorkerRead.plain,h1,t1,h2,t2,wait,conclude]
  exact poll_equal _ _ size _

end WorkerSend
