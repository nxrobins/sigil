import RecursiveWasm.Helper

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def decremented (i x : Nat) (v : Word) : Frame :=
  ⟨⟨suffix [.set 5,.int 1,.call 0,.get 5,.call (8+(1-i)),.set 4,.get 4,.ret],labels⟩,
    writeLocal (leftLocals i (x+1)) 6 (.i64 (word 1)),[.i64 v]⟩

def suspended (i x : Nat) : SavedFrame :=
  ⟨8+(1-i),⟨⟨suffix [.set 4,.get 4,.ret],labels⟩,
    writeLocal (decremented i x (word x)).locals 5 (.i64 (word x)),[]⟩⟩

def waiting (i x : Nat) : Frame :=
  ⟨⟨suffix [.call 0,.get 5,.call (8+(1-i)),.set 4,.get 4,.ret],labels⟩,
    (suspended i x).continuation.locals,[.i32 1]⟩

def charged (i x : Nat) : Frame :=
  ⟨⟨suffix [.get 5,.call (8+(1-i)),.set 4,.get 4,.ret],labels⟩,
    (suspended i x).continuation.locals,[]⟩

theorem word_eq {x} (hx : x < 2^64) : (word x).toNat = x := by
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]

theorem sub_one (x) : word (x+1) - word 1 = word x := by
  unfold word
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem operand (p i) (hi : i < 2) (x) (hx : x+1 < 256) (c r b) :
    Follows fromAIR p (inside i (x+1) (c::r) b) (quiet (depth r) 15)
      (.live (waiting i x) (c::r) b) := by
  have choices : i = 0 ∨ i = 1 := by omega
  have reach : Follows fromAIR p (.live (arm i x) (c::r) b) (quiet (depth r) 5)
      (.live (decremented i x (word (x+1) - word 1)) (c::r) b) := by
    rcases choices with rfl|rfl <;> rfl
  rw [sub_one] at reach
  exact ((guard_run p i hi x hx c r b).join reach).join (ys := quiet (depth r) 2)
    (by rcases choices with rfl|rfl <;> rfl)

def failed (d : Nat) := quiet d 15 ++ [(d,.refused)]
def descent (d j x : Nat) := quiet d 15 ++ [(d,.paid),(d,.quiet),(d,.enter (8+j) x)]

theorem denied (p i) (hi : i < 2) (x) (hx : x+1 < 256) (c r) :
    Follows fromAIR p (inside i (x+1) (c::r) 0) (failed (depth r)) (.exhausted (c::r) (waiting i x)) :=
  (operand p i hi x hx c r 0).join (ys := [(depth r,.refused)]) (by rfl)

theorem debit_only (p i x c r b) :
    Follows fromAIR p (.live (waiting i x) (c::r) (b+1)) [(depth r,.paid)]
      (.live (charged i x) (c::r) b) := by rfl

theorem descend (p i) (hi : i < 2) (x) (hx : x+1 < 256) (c r b) :
    Follows fromAIR p (inside i (x+1) (c::r) (b+1)) (descent (depth r) (1-i) x)
      (inside (1-i) x (suspended i x::c::r) b) := by
  have push : Follows fromAIR p (.live (charged i x) (c::r) b)
      [(depth r,.quiet),(depth r,.enter (8+(1-i)) (word x).toNat)]
      (inside (1-i) x (suspended i x::c::r) b) := by
    have choices : i = 0 ∨ i = 1 := by omega
    rcases choices with rfl|rfl <;> rfl
  rw [word_eq (by omega : x < 2^64)] at push
  exact (operand p i hi x hx c r (b+1)).join ((debit_only p i x c r b).join push)

def ascent (d id v : Nat) : Tape := quiet d 2 ++ [(d,.leave id v)]

theorem ascend (p i) (hi : i < 2) (x c r b v) (hv : v < 2^64) :
    Follows fromAIR p (leaveTo (suspended i x) (c::r) v b)
      (ascent (depth r) c.target v) (leaveTo c r v b) := by
  have choices : i = 0 ∨ i = 1 := by omega
  have h : Follows fromAIR p (leaveTo (suspended i x) (c::r) v b)
      (ascent (depth r) c.target (word v).toNat) (leaveTo c r v b) := by
    rcases choices with rfl|rfl <;> rfl
  rw [word_eq hv] at h
  exact h
end RecursiveWasm
