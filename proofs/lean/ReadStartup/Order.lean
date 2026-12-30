import ReadStartup.Startup

namespace ReadStartup
open ReadRuntime CsvRead

def attempts (c r) :=
  if 53 ∈ (startup c r).blocks then journal c.writes r else []

theorem order : ∀ t ∈ program, 78 ∉ t.body ∧ 78 ∉ t.failure ∧ 145 ∈ t.failure ∧
    (53 ∈ t.body ↔ t.test = .allocate) ∧ (57 ∈ t.body ↔ t.test = .write) ∧
    53 ∉ t.failure ∧ 57 ∉ t.failure := by
  simp [program]

theorem no_call {c r g} (h : (startup c r).failed = some g) :
    78 ∉ (startup c r).blocks ∧ 145 ∈ (startup c r).blocks := by
  obtain ⟨front,b,rest,l,_,_,_,blocks⟩ := failed _ _ h
  have t := order b (by rw [l]; simp)
  have no : 78 ∉ front.flatMap Branch.body := by
    intro occ
    obtain ⟨s,mem,bad⟩ := List.mem_flatMap.mp occ
    exact (order s (by rw [l]; simp [mem])).1 bad
  unfold startup
  rw [blocks]
  simp [no,t.1,t.2.1,t.2.2.1]

theorem call_iff (c r) : 78 ∈ (startup c r).blocks ↔ Ready c r := by
  rw [← iff_ready]
  cases eq : (startup c r).failed with
  | some g => simp [no_call eq]
  | none =>
    unfold startup
    rw [visited _ _ eq]
    simp [entryBlocks]

theorem over_granted {c : Config} {r : Request} (bad : 256 < r.roots.length)
    (engine : c.engine) (sigil : c.sigil) (ffi : c.ffi) :
    (startup c r).failed = some .grants ∧ 18 ∉ (startup c r).blocks ∧ attempts c r = [] := by
  simp [attempts,startup,program,walk,test,engine,sigil,ffi,Nat.not_le.mpr bad]

theorem reached {c r} (h : Ready c r) :
    attempts c r = journal c.writes r ∧ (startup c r).blocks =
      program.flatMap Branch.body ++ entryBlocks := by
  have eq := visited _ _ ((iff_ready c r).mpr h)
  have mem : 53 ∈ program.flatMap Branch.body := by decide +kernel
  simp [attempts,startup,eq,mem]

theorem no_conversion_fault {c r} : (startup c r).failed ≠ some .convert := by
  by_cases size : r.input.length ≤ memoryLimit
  · intro h
    obtain ⟨_,_,_,_,_,_,bad,_⟩ := failed _ _ h
    have small : r.input.length < word := by unfold memoryLimit word at *; omega
    simp [test,small] at bad
  · simp only [startup,program,walk,test,size,decide_false,Bool.false_eq_true,if_false]
    repeat' split <;> simp

theorem effects {c r} (gate : 53 ∈ (startup c r).blocks) :
    empty.apply (attempts c r) = prepared c.writes r ∧
    hooks (attempts c r) = [] := by
  rw [attempts,if_pos gate]
  exact ⟨rfl,no_hook ..⟩

end ReadStartup
