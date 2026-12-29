import Expressions.Instances

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

-- Each row records literal input, interpreter fee and block count,
-- then compiler fee and block count. No expected values are taken
-- from the guests. The two specifications must agree independently.
structure Trial where
  xs : Array UInt8
  a : Nat
  n : Nat
  b : Nat
  k : Nat
deriving Repr, DecidableEq

def casesToCheck : List Trial :=
  [
    ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0], 21, 51, 21, 47⟩,
    ⟨#[0, 42, 0, 0, 0, 0, 0, 0, 0], 22, 53, 21, 47⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 128], 39, 87, 21, 47⟩,
    ⟨#[0, 255, 255, 255, 255, 255, 255, 255, 127], 39, 87, 21, 47⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 128, 1], 58, 130, 22, 55⟩,
    ⟨#[0, 255, 255, 255, 255, 255, 255, 255, 255, 2], 40, 94, 22, 55⟩,
    ⟨#[0, 255, 255, 255, 255, 255, 255, 255, 127, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3], 77, 174, 42, 100⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 4], 60, 141, 42, 100⟩,
    ⟨#[0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 251, 255, 255, 255, 255, 255, 255, 255, 5], 60, 142, 42, 100⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5], 59, 140, 42, 100⟩,
    ⟨#[0, 253, 255, 255, 255, 255, 255, 255, 255, 0, 11, 0, 0, 0, 0, 0, 0, 0, 6], 59, 141, 42, 101⟩,
    ⟨#[0, 80, 10, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 7], 62, 148, 42, 101⟩,
    ⟨#[0, 248, 255, 255, 255, 255, 255, 255, 255, 0, 15, 0, 0, 0, 0, 0, 0, 0, 8], 59, 143, 42, 101⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 5, 1], 117, 272, 64, 161⟩,
    ⟨#[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 4, 5, 2], 116, 271, 64, 161⟩,
    ⟨#[], 1, 4, 1, 4⟩,
    ⟨#[0, 1, 2, 3, 4, 5, 6, 7], 1, 5, 1, 5⟩,
    ⟨#[3], 1, 5, 1, 5⟩,
    ⟨#[254], 1, 5, 1, 5⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], 21, 50, 41, 90⟩,
    ⟨#[0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], 11, 28, 21, 48⟩,
    ⟨#[0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 5], 39, 92, 22, 59⟩,
    ⟨#[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 255], 39, 97, 41, 97⟩,
    ⟨#[0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 3], 58, 139, 42, 105⟩ ]

def passes (r : Trial) :=
  confirms .interpreter r.xs r.a r.n && confirms .compiler r.xs r.b r.k

set_option maxHeartbeats 160000000 in
theorem passed : casesToCheck.all passes = true := by decide +kernel

theorem trials {r : Trial} (mem : r ∈ casesToCheck) :
    Instance .interpreter r.xs r.a r.n ∧ Instance .compiler r.xs r.b r.k := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp passed r mem)
  exact ⟨confirmed h.1,confirmed h.2⟩

end Air

end Expressions
