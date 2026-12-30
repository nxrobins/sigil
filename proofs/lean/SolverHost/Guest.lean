import SolverHost.Contract

namespace SolverHost
open DirectoryHost (arguments exposure View)
open FileWrite (returned)

def invoke (image : FileWrite.Image) (c : Call) (fuel : Nat) (o : Observation) :
    Option (View × Nat) := do
  guard (image = template ∧ c.grants ≤ 256)
  guard (0 < fuel)
  let (q,toolFrame) ← arguments c.arg.ptr c.arg.len
  let (arg,wrapper) ← arguments q.ptr q.len
  let x ← returned wrapper (route {c with arg} o).code
  let value ← returned toolFrame x
  return (⟨c.input,value⟩, fuel-1)

theorem entry {img c n o v} :
    invoke img c n o = some v ↔ img = template ∧ Ready c n ∧
      v = (⟨c.input,(route c o).code⟩,n-1) := by
  obtain ⟨g,hit,ret⟩ := DirectoryHost.stack c.arg.ptr c.arg.len
  by_cases h : img = template ∧ c.grants ≤ 256
  · by_cases b : 0 < n <;> simp [invoke,guard,failure,h,b,hit,ret,Ready,eq_comm]
  · simp [invoke,guard,failure,h,Ready]
    grind

theorem wrong_entry (c n o) :
    invoke {template with entry := "z3__check"} c n o = none := by
  have ne : ({template with entry := "z3__check"} : FileWrite.Image) ≠ template :=
    fun eq => separate.2.2 (congrArg FileWrite.Image.entry eq.symm)
  simp [invoke,guard,failure,ne]

variable {p : Package} {c : Call} {n : Nat} {o : Observation} {f : Filter}
  {e : Evidence} {z : Int}

theorem guest (ok : verify p c n o f e = some z) :
    invoke p.image c n o = some (⟨c.input,z⟩,e.remaining) := by
  obtain ⟨rfl,ready,rfl,rfl⟩ := verified.mp ok
  exact entry.mpr ⟨rfl,ready,rfl⟩

/-- A scalar 1 at the tool boundary means a one-byte result starting
    at address zero. Without a fresh zero prefix it need not expose zero. -/
theorem bytes_one {i : KeyValue.Input} {b bs} (mem : i.memory = b :: bs) :
    exposure ⟨i,1⟩ = .ok [b] := by
  simp [exposure,KeyValue.word,FileWrite.bodyCap,mem]

theorem bytes_zero (i : KeyValue.Input) : exposure ⟨i,0⟩ = .ok [] := by rfl

theorem trapped (i : KeyValue.Input) {z : Int} (h : z < 0) :
    exposure ⟨i,z⟩ = .error (-z) := by simp [exposure,h]

theorem no_work {img n o} (h : n = 0 ∨ 256 < c.grants) :
    invoke img c n o = none ∧ verify p c n o f e = none := by
  have bad : ¬ Ready c n := by unfold Ready; omega
  constructor
  · cases eq : invoke img c n o with
    | none => rfl
    | some v => exact False.elim (bad (entry.mp eq).2.1)
  · simp [verify,matchesCall,bad]

end SolverHost
