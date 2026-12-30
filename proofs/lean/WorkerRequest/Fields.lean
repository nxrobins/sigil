import WorkerReply.Claim

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Sequential readers have no backtracking. The unconsumed suffix
    belongs to the next reader. -/
abbrev Reader (α : Type) := Bytes → Option (α × Bytes)

def block (n : Nat) (xs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ xs.length then some (xs.take n,xs.drop n) else none

theorem block_iff (n : Nat) (xs a rest : Bytes) :
    block n xs = some (a,rest) ↔ a.length = n ∧ xs = a ++ rest := by
  unfold block
  constructor
  · split
    · rename_i le
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp [Nat.min_eq_left le], (List.take_append_drop n xs).symm⟩
    · simp
  · rintro ⟨rfl,rfl⟩
    rw [if_pos (by simp),List.take_left,List.drop_left]

def consume (want xs : Bytes) : Option Bytes :=
  if xs.take want.length = want then some (xs.drop want.length) else none

theorem consume_iff (want xs rest : Bytes) :
    consume want xs = some rest ↔ xs = want ++ rest := by
  unfold consume
  constructor
  · split
    · rename_i eq
      intro h
      rw [← Option.some.inj h]
      exact (List.take_append_drop want.length xs).symm.trans
        (congrArg (· ++ xs.drop want.length) eq)
    · simp
  · rintro rfl
    rw [List.take_left,List.drop_left,if_pos rfl]

def bounded (limit : Nat) : Reader Bytes := fun xs => do
  let (len,tail) ← word 4 xs
  if len ≤ limit then block len tail else none

theorem bounded_iff (limit : Nat) (cap : limit < 256^4) (xs data rest : Bytes) :
    bounded limit xs = some (data,rest) ↔
      data.length ≤ limit ∧ xs = field data rest := by
  constructor
  · intro ok
    obtain ⟨⟨n,tail⟩,got,next⟩ := Option.bind_eq_some_iff.mp ok
    simp only at next
    split at next
    · obtain ⟨rfl,rfl⟩ := (block_iff ..).mp next
      exact ⟨by assumption,((word_iff ..).mp got).2⟩
    · contradiction
  · rintro ⟨small,rfl⟩
    unfold bounded
    apply Option.bind_eq_some_iff.mpr
    refine ⟨(data.length,data ++ rest),
      (word_iff ..).mpr ⟨Nat.lt_of_le_of_lt small cap,rfl⟩,?_⟩
    simp [small,block_iff]

def byte : Reader UInt8
  | [] => none
  | b :: rest => some (b,rest)

theorem byte_iff (xs : Bytes) (b : UInt8) (rest : Bytes) :
    byte xs = some (b,rest) ↔ xs = b :: rest := by
  cases xs <;> simp [byte]

def nonce (xs : Bytes) : Option (Digest × Bytes) :=
  if h : 32 ≤ xs.length then
    some (⟨xs.take 32,by simp [Nat.min_eq_left h]⟩,xs.drop 32)
  else none

theorem nonce_iff (xs : Bytes) (d : Digest) (rest : Bytes) :
    nonce xs = some (d,rest) ↔ xs = d.val ++ rest := by
  unfold nonce
  split
  · rename_i le
    have h := block_iff 32 xs d.val rest
    simp only [block,if_pos le,Option.some.injEq,Prod.mk.injEq,d.property,true_and] at h
    simp only [Option.some.injEq,Prod.mk.injEq,Subtype.ext_iff]
    exact h
  · rename_i lt
    simp
    intro eq
    rw [eq,List.length_append,d.property] at lt
    omega

/-- Eliminate one pair-producing parser without expanding its internals. -/
theorem following {α β : Type} (p : Option (α × Bytes)) (f : α × Bytes → Option β) (x : β) :
    (p.bind f) = some x ↔
      ∃ v tail, p = some (v,tail) ∧ f (v,tail) = some x := by
  simp only [Option.bind_eq_some_iff,Prod.exists]
end WorkerRequest
