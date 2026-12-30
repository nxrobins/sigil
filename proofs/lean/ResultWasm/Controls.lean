import ResultWasm.Safety
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A single byte anywhere in this image, including an unused export or
-- unreachable tail, belongs to the subject of the theorem.
theorem changed {o v rows raw i a b}
    (h : matchesImage o v rows raw = true) (atByte : raw[i]? = some a) (diff : b ≠ a) :
    matchesImage o v rows (raw.set i b) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have same := (exact_image.mp pass).2.trans (exact_image.mp h).2.symm
  have len := (List.getElem?_eq_some_iff.mp atByte).choose
  have after : (raw.set i b)[i]? = some b := by simp [len]
  rw [same,atByte] at after
  exact diff (Option.some.inj after.symm)

theorem invalid_bytes {o rows raw saved} (wrong : raw ≠ encode o .aligned) :
    eligible o rows raw saved = false :=
  Bool.eq_false_iff.mpr fun pass => wrong (eligible_iff.mp pass).2.1

def probes : List (Nat × UInt8) :=
  [(0,1),(224,4),(234,0),(248,129),(306,8),(321,11),(328,0),(375,0x55),
   (393,4),(413,8),(546,9),(565,0),(632,1),(720,0x55),(745,11),(784,10),
   (797,0),(835,0x37),(850,0x7c),(877,1),(919,1),(924,0),(982,0)]

theorem mutations :
    let raw := encode .libraryFirst .aligned
    (∀ p ∈ probes, raw[p.1]? ≠ some p.2 ∧ p.1 < raw.length) ∧
    decode .libraryFirst (raw.set 919 1) = none ∧
    decode .libraryFirst (raw.set 982 0) = none ∧
    decode .libraryFirst (raw ++ [0]) = none ∧
    decode .libraryFirst (raw.take 982) = none ∧
    (decode .libraryFirst (raw.set 797 0)).isSome = true ∧
    (decode .libraryFirst (raw.set 375 0x55)).isSome = true ∧
    decode .toolFirst raw = none := by decide +kernel

def examplePair (x y : Byte) : Input := [x,y]

theorem boundaries :
    let good := examplePair 53 50
    let bad := examplePair 47 50
    (schedule .aligned good).length = 202 ∧ (schedule .actual good).length = 197 ∧
    (schedule .aligned bad).length = 101 ∧ (schedule .actual bad).length = 106 ∧
    (paid .aligned good 3 11).length = 60 ∧ pending .aligned good 3 11 = some (.alloc 12) ∧
    (paid .aligned good 3 12).length = 80 ∧ pending .aligned good 3 12 = some .pay ∧
    (paid .aligned good 7 36).length = 181 ∧ pending .aligned good 7 36 = some (.alloc 1) ∧
    pending .aligned good 7 37 = none ∧ pending .actual good 7 36 = none ∧
    (paid .actual bad 3 12).length = 85 ∧ pending .actual bad 3 12 = some (.alloc 1) ∧
    pending .aligned bad 3 12 = none := by decide +kernel

end ResultWasm
