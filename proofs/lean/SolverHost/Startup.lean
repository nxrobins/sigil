import SolverHost.Judgment

namespace SolverHost
open DirectoryHost (exposure)
open HttpHost (utf)
open CNF (wire Formula Satisfiable)

def blank : Bytes := 0 :: List.replicate 1023 0

theorem offset : blank.length = 1024 := by simp only [blank,List.length_cons,List.length_replicate]

/-- The reviewed module has no data segments. The high-level start
    premise allows any trailing capacity after the installed argument. -/
def fresh (grants : Nat) (xs tail : Bytes) : Call :=
  ⟨grants,⟨blank ++ xs ++ tail,1024+xs.length,true⟩,
    ⟨1024,Int32.ofNat xs.length⟩⟩

theorem installed {g xs t} (size : xs.length ≤ cap) :
    FileWrite.copy (fresh g xs t).input.memory cap (fresh g xs t).arg = .ok xs := by
  have small : xs.length < 2^31 := by unfold cap at size; omega
  have endPos : 1024+xs.length ≤ (fresh g xs t).input.memory.length := by
    simp only [fresh,List.length_append,offset]
    omega
  have cp := FileWrite.input_copy _ 1024 xs.length cap (by decide) small endPos size
  apply cp.trans
  simp only [fresh,List.append_assoc,List.drop_left' offset,List.take_left]

theorem ready_query {g xs t} (grant : g ≠ 0) (size : xs.length ≤ cap)
    (text : (utf xs).isNone = false) (clean : xs.contains 0 = false) :
    Valid (fresh g xs t) xs := ⟨grant,rfl,installed size,text,clean⟩

theorem oversized {g xs t} (grant : g ≠ 0) (large : cap < xs.length)
    (fits : xs.length < 2^31) (o : Observation) :
    route (fresh g xs t) o = .over := by
  simp [route,fresh,grant,Int32.toInt_ofNat_of_lt fits,large]

theorem fresh_byte (g xs t) :
    exposure ⟨(fresh g xs t).input,1⟩ = .ok [0] := by
  exact bytes_one (bs := List.replicate 1023 0 ++ xs ++ t) rfl

theorem successful {p n o f e z g xs t}
    (ok : verify p (fresh g xs t) n o f e = some z) (h : 0 ≤ z) :
    (o = .sat ∧ z = 1 ∧ exposure ⟨(fresh g xs t).input,z⟩ = .ok [0]) ∨
    (o = .unsat ∧ z = 0 ∧ exposure ⟨(fresh g xs t).input,z⟩ = .ok []) := by
  have result : z = 0 ∨ z = 1 := by
    by_cases v : z ≠ 0 ∧ z ≠ 1
    · have fault := (negative ok v).1; omega
    · omega
  obtain ⟨⟨_,valid⟩,obs⟩ := (verdict ok).mp result
  have reply := (backend_result ok valid).1
  rcases obs with rfl|rfl
  · subst z; exact .inr ⟨rfl,rfl,bytes_zero _⟩
  · subst z; exact .inl ⟨rfl,rfl,fresh_byte ..⟩

set_option maxRecDepth 4096 in
theorem guaranteed {g n xs tail o} (ready : Ready (fresh g xs tail) n)
    (valid : Valid (fresh g xs tail) xs) (f : Filter) :
    let c := fresh g xs tail
    let e := expected c n f (.solve xs o)
    verify canonical c n o f e = some o.code ∧
    invoke template c n o = some (⟨c.input,o.code⟩,n-1) ∧
    e.diagnostics = [] := by
  have ok := complete ready o f
  rw [solves.mpr ⟨valid,rfl⟩] at ok
  have empty := diagnostics ok
  simp only [beq_iff_eq, Bool.and_eq_true,valid.1,and_false,if_false] at empty
  exact ⟨ok,guest ok,empty⟩

end SolverHost
