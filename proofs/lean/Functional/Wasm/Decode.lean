import Functional.Wasm.Binary

namespace Functional.Wasm

abbrev Parse (α : Type) := Bytes → Option (α × Bytes)

/-- Only indices, counts and lengths below 16384 can occur here. -/
def unsigned : Parse Nat
  | [] => none
  | b :: rest => do
    if b < 128 then return (b.toNat, rest)
    let c :: tail := rest | none
    guard (0 < c && c < 128)
    return (b.toNat - 128 + 128 * c.toNat, tail)

/-- Reject a negative sign bit on the final group. 'parse' below checks
    canonical encoding even for a redundant positive sign extension. -/
def positive : Nat → Parse Nat
  | 0, _ | _, [] => none
  | k+1, b :: rest => do
    if b < 64 then return (b.toNat, rest)
    guard (128 ≤ b)
    let (n, tail) ← positive k rest
    return (b.toNat - 128 + 128 * n, tail)

def atom (b : UInt8) (xs : Bytes) : Option (Inst × Bytes) := do
  match b.toNat with
  | 32 => return (← unsigned xs).map Inst.get id
  | 33 => return (← unsigned xs).map Inst.set id
  | 65 =>
    let (n, tail) ← positive 5 xs
    guard (n < 2^31)
    return (.const32 n, tail)
  | 66 => return (← positive 5 xs).map Inst.const64 id
  | 124 => return (.add, xs)
  | 126 => return (.mul, xs)
  | 83 => return (.ltS, xs)
  | 81 => return (.eq, xs)
  | 69 => return (.eqz, xs)
  | 167 => return (.wrap, xs)
  | 173 => return (.extend, xs)
  | 45 =>
    let 0 :: 0 :: tail := xs | none
    return (.load8, tail)
  | 16 => return (← unsigned xs).map Inst.call id
  | 12 => return (← unsigned xs).map Inst.br id
  | 13 => return (← unsigned xs).map Inst.brIf id
  | 15 => return (.ret, xs)
  | _ => none

/-- The caller must consume the exact delimiter. Bound recursion before
    reading untrusted instructions. Empty 'else' is encoded explicitly. -/
def expression : Nat → Parse Code
  | 0, _ | _, [] => none
  | k+1, b :: rest => do
    match b.toNat with
    | 5 | 11 => return (.stop, b :: rest)
    | 2 | 3 =>
      let 64 :: inner := rest | none
      let (body, 11 :: after) ← expression k inner | none
      let (next, tail) ← expression k after
      return (if b = 2 then .block body next else .loop body next, tail)
    | 4 =>
      let 64 :: inner := rest | none
      let (yes, 5 :: mid) ← expression k inner | none
      let (no, 11 :: after) ← expression k mid | none
      let (next, tail) ← expression k after
      return (.cond yes no next, tail)
    | _ =>
      let (i, after) ← atom b rest
      let (next, tail) ← expression k after
      return (.op i next, tail)

def localGroups : Nat → Parse (List Kind)
  | 0, xs => some ([], xs)
  | n+1, 1 :: t :: tail => do
    let ty ← match t.toNat with
      | 126 => some Kind.i64
      | 127 => some Kind.i32
      | _ => none
    let (rest, after) ← localGroups n tail
    return (ty :: rest, after)
  | _, _ => none

def frame (xs : Bytes) : Option (Bytes × Bytes) := do
  let (n, rest) ← unsigned xs
  guard (n ≤ rest.length)
  return (rest.take n, rest.drop n)

def readModule (raw : Bytes) : Option Body := do
  guard (raw.length ≤ 512)
  guard (raw.take declarations.length == declarations)
  let 10 :: rest := raw.drop declarations.length | none
  let (1 :: code, custom) ← frame rest | none
  guard (custom == profile)
  let (fn, []) ← frame code | none
  let (n, xs) ← unsigned fn
  guard (n ≤ 15)
  let (locals, body) ← localGroups n xs
  let (instrs, [11]) ← expression 96 body | none
  return ⟨locals, instrs⟩

def parse (raw : Bytes) : Option Body := do
  let b ← readModule raw
  guard (binary b == raw)
  return b

theorem parse_exact {raw : Bytes} {b : Body} (h : parse raw = some b) :
    readModule raw = some b ∧ binary b = raw := by
  unfold parse at h
  cases hr : readModule raw with
  | none => simp [hr] at h
  | some a =>
    by_cases he : binary a = raw
    · have eq : a = b := by simpa [hr, guard, he] using h
      subst a
      exact ⟨rfl, he⟩
    · simp [hr, guard, he] at h
      cases h

end Functional.Wasm
