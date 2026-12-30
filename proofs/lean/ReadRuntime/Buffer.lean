import CsvRead.Replay

namespace ReadRuntime
open CsvRead

abbrev page := 65536

/-- Observations of the Wasmtime helper calls after input placement.
    Each flag is consulted only if the corresponding call is reached. -/
structure Arena where
  pages : Nat
  growOK : Bool := true
  setOK : Bool := true
  copyOK : Bool := true
  deriving DecidableEq, Repr

def Arena.size (a : Arena) := a.pages * page

structure Placed (a : Arena) (r : Request) (m : Memory) : Prop where
  limit : a.pages ≤ 256
  allocated : r.bump ≤ a.size
  path : Holds m 1024 r.input

theorem Placed.fits {a r m} (h : Placed a r m) : r.bump ≤ memoryLimit := by
  have le := h.limit
  have size := h.allocated
  simp only [Arena.size,page,memoryLimit] at *
  omega

/-- Signed argument checks precede the cap. Guest limits make the
    checked addition exact on the 64-bit host. -/
def slice (m : Memory) (size : Nat) (p n : Int) : Except Issue String := do
  if n < 0 || p < 0 then throw .malformed
  if n.toNat > pathLimit then throw .longPath
  if p.toNat + n.toNat > size then throw .malformed
  let some xs := copyOut m p.toNat n.toNat | throw .malformed
  let some text := String.fromUTF8? (ByteArray.mk xs.toArray) | throw .malformed
  return text

def textOf (r : Request) : Except Issue String :=
  if r.input.length > pathLimit then .error .longPath
  else match r.text with
  | some s => .ok s
  | none => .error .malformed

theorem decode {a r m} (h : Placed a r m) :
    slice m a.size 1024 r.input.length = textOf r := by
  have eq := copy_prefix h.path r.input.length (Nat.le_refl _)
  rw [List.take_length] at eq
  have room : ¬1024 + r.input.length > a.size := Nat.not_lt.mpr h.allocated
  unfold slice textOf Request.text
  by_cases big : r.input.length > pathLimit
  · simp [big]; rfl
  · have pos : ¬ (r.input.length : Int) < 0 := by omega
    simp [big,room,eq,pos]
    cases String.fromUTF8? (ByteArray.mk r.input.toArray) <;> rfl

theorem signed {m size p n} (neg : n < 0 ∨ p < 0) : slice m size p n = .error .malformed := by
  rcases neg with h | h <;> simp [slice,h] <;> rfl

def pack (p n : Nat) : Int := Int.ofNat ((p <<< 32) ||| n)

theorem abi {p n} (hp : p ≤ memoryLimit) (hn : n ≤ fileLimit) :
    pack p n = packed p n ∧ 0 ≤ pack p n ∧ pack p n < 9223372036854775808 ∧
    (pack p n).toNat / word = p ∧ (pack p n).toNat % word = n := by
  have lt : n < 2^32 := by unfold fileLimit at hn; omega
  have eq : pack p n = packed p n := by
    rw [pack,← Nat.shiftLeft_add_eq_or_of_lt lt,Nat.shiftLeft_eq]
    rfl
  rw [eq]
  obtain ⟨lo,hi,_⟩ := CsvRead.range hp hn
  refine ⟨rfl,lo,hi,?_⟩
  simp only [packed,word,Int.toNat_natCast]
  omega

def extra (size endPos : Nat) := (endPos - size + (page-1)) / page

theorem roundup {size endPos} (need : size < endPos) :
    let d := extra size endPos
    0 < d ∧ size + (d-1)*page < endPos ∧ endPos ≤ size + d*page := by
  simp only [extra,page]
  omega

theorem pages_fit {a : Arena} {endPos} (need : a.size < endPos)
    (room : endPos ≤ memoryLimit) : a.pages + extra a.size endPos ≤ 256 := by
  simp only [extra,Arena.size,page,memoryLimit] at *
  omega

end ReadRuntime
