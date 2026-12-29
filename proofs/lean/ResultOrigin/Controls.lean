import ResultOrigin.Origin
namespace ResultOrigin
open Fallible

theorem wrong_issuer {id : String} (h : id ≠ compiler) (o owner rows raw saved) :
    accepts o id owner rows raw saved = false := by
  simp [accepts,h]

theorem changed_owner {o owner} (h : owner ≠ expected o) (id rows raw saved) :
    accepts o id owner rows raw saved = false := by
  simp [accepts,h]

-- A source type named "error" and an inferred hole are distinguishable
-- even when the two complementary instances share a specialization key.
abbrev Args := Option String × Option String

def left : Args := (some "error", none)
def right : Args := (none, some "error")
def scalar : Args := (some "i64", none)

theorem collisions :
    run none [.first left, .reuse right] = none ∧
    run none [.first right, .reuse left] = none ∧
    run none [.first scalar, .reuse scalar, .reuse scalar] = some scalar ∧
    run none [.reuse scalar] = none ∧
    run none [.first scalar, .conflict, .first scalar] = none ∧
    run none [.first scalar, .first scalar] = none := by decide +kernel

theorem unbound (o id rows raw saved) : accepts o id [] rows raw saved = false := by
  apply changed_owner
  cases o <;> decide +kernel

end ResultOrigin
