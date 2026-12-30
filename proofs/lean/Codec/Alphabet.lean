import Codec.Contract

namespace Codec

-- Arithmetic helpers follow the four distinct SIGIL function bodies.
-- The delimiter is deliberately outside the data alphabet.
def mapBlock (x : Nat) : Byte := Fin.ofNat 256 (
  if x < 26 then 65+x else if x < 52 then 97+x-26
  else if x < 62 then 48+x-52 else if x = 62 then 43 else 47)

def mapStream (x : Nat) : Byte := Fin.ofNat 256 (
  if x ≥ 52 then
    if x ≥ 62 then if x = 63 then 47 else 43
    else x-4
  else if x ≥ 26 then x+71 else x+65)

def index (c : Byte) : Nat :=
  let n := c.val
  if n = 43 then 62 else if n = 47 then 63
  else if 97 ≤ n ∧ n ≤ 122 then n-71
  else if 65 ≤ n ∧ n ≤ 90 then n-65
  else if 48 ≤ n ∧ n ≤ 57 then n+4 else 64

def value (c : Byte) : Nat :=
  let n := c.val
  if n < 65 then
    if n < 48 then if n = 43 then 62 else if n = 47 then 63 else 64
    else if n < 58 then n+4 else 64
  else if n < 91 then n-65 else if n < 97 then 64 else if n < 123 then n-71 else 64

set_option maxRecDepth 4096

theorem sextets : ∀ i : Fin 64, mapBlock i.val = digit i.val ∧
    mapStream i.val = digit i.val ∧ index (digit i.val) = i.val ∧ digit i.val ≠ 61 := by
  decide +kernel

theorem octets : ∀ c : Byte, value c = index c ∧
    (index c = 64 ∨ (index c < 64 ∧ digit (index c) = c)) := by
  decide +kernel

theorem block_map {n : Nat} (h : n < 64) : mapBlock n = digit n := (sextets ⟨n,h⟩).1
theorem stream_map {n : Nat} (h : n < 64) : mapStream n = digit n := (sextets ⟨n,h⟩).2.1
theorem recover {n : Nat} (h : n < 64) : index (digit n) = n := (sextets ⟨n,h⟩).2.2.1
theorem unpadded {n : Nat} (h : n < 64) : digit n ≠ 61 := (sextets ⟨n,h⟩).2.2.2

theorem symbol {c : Byte} (h : index c ≠ 64) : index c < 64 ∧ digit (index c) = c :=
  (octets c).2.resolve_left h

theorem pad : index 61 = 64 := by decide

theorem real_symbol {c : Byte} (h : index c ≠ 64) : c ≠ 61 := by
  intro eq
  exact h (eq.symm ▸ pad)

end Codec
