import SourceCore.Lexer
import Functional.Wasm.Catalogue

/- Canonical framing for the 13 fields captured by the M1 example.
   The byte identity result makes no semantic claim about opaque fields. -/
namespace SourceCore
open Functional.Wasm.Catalogue

def be : Nat → Nat → List UInt8
  | 0, _ => []
  | k+1, n => be k (n / 256) ++ [UInt8.ofNat (n % 256)]

def readBE (bs : List UInt8) : Nat :=
  bs.foldl (fun a x => a * 256 + x.toNat) 0

theorem be_length (k n : Nat) : (be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem be_roundtrip (k n : Nat) (h : n < 256^k) : readBE (be k n) = n := by
  induction k generalizing n with
  | zero => simp at h; exact h.symm
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have step := ih (n/256) (by omega)
    unfold readBE at *
    simp only [be, List.foldl_append, step, List.foldl_cons, List.foldl_nil,
      UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod]
    omega

structure Record where
  name : Bytes
  text : Bytes
  host : Bytes
  typed : Bytes
  desugared : Bytes
  a0 : Bytes
  a1 : Bytes
  a2 : Bytes
  csir : Bytes
  info : Bytes
  selection : Bytes
  inner : Bytes
  outer : Bytes

def Record.fields (r : Record) :=
  [r.name,r.text,r.host,r.typed,r.desugared,r.a0,r.a1,r.a2,
   r.csir,r.info,r.selection,r.inner,r.outer]

def Record.sections (r : Record) : Sections :=
  ⟨r.a0.toByteArray,r.a1.toByteArray,r.a2.toByteArray,
   r.selection.toByteArray,r.inner.toByteArray,r.outer.toByteArray⟩

def frames (tag : Nat) : List Bytes → Bytes
  | [] => []
  | head :: tail => UInt8.ofNat tag ::
      ((be 4 head.length).reverse ++ (head ++ frames (tag+1) tail))

def Record.encode (r : Record) :=
  [83,73,71,73,76,45,70,67,1] ++ frames 1 r.fields

theorem frames_unique {tag : Nat} {xs ys : List Bytes}
    (small : (frames tag xs).length ≤ 4194304)
    (same : frames tag xs = frames tag ys) : xs = ys := by
  induction xs generalizing ys tag with
  | nil => cases ys <;> simp_all [frames]
  | cons x xs ih =>
    cases ys with
    | nil => simp [frames] at same
    | cons y ys =>
      have other : (frames tag (y :: ys)).length ≤ 4194304 := same ▸ small
      simp only [frames,List.length_cons,List.length_append,List.length_reverse,be_length] at small other
      simp only [frames,List.cons.injEq,true_and] at same
      obtain ⟨len,rest⟩ := List.append_inj same (by simp [be_length])
      have prefixEq := congrArg List.reverse len
      simp only [List.reverse_reverse] at prefixEq
      have sizes := congrArg readBE prefixEq
      rw [be_roundtrip _ _ (by omega),be_roundtrip _ _ (by omega)] at sizes
      obtain ⟨rfl,eq⟩ := List.append_inj rest sizes
      exact congrArg (List.cons _) (ih (by omega) eq)

theorem unique {x y : Record} (small : x.encode.length ≤ 4194304)
    (same : x.encode = y.encode) : x = y := by
  have parts := frames_unique (tag := 1) (xs := x.fields) (ys := y.fields)
    (by simp [Record.encode] at small; omega) (by simpa [Record.encode] using same)
  cases x
  cases y
  simp only [Record.fields,List.cons.injEq] at parts
  simp_all

end SourceCore
