import RecursiveWasm.Prefixes

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def quiet (d n : Nat) : Tape := List.replicate n (d,.quiet)

def selection (i : Nat) := if i = 0 then fromAIR.even else fromAIR.odd

def inside (i x : Nat) (stack : Callers) (b : Nat) : State :=
  .live (enter (selection i) (word x)) stack b

def leaveTo (caller : SavedFrame) (rest : Callers) (v b : Nat) : State :=
  .live (resume caller.continuation (word v)) rest b

def depth (rest : Callers) := rest.length + 2

def leafTicks (d id v : Nat) : Tape := quiet d 11 ++ [(d,.leave id v)]

theorem leaf_run (p i) (hi : i < 2) (caller rest b) :
    Follows fromAIR p (inside i 0 (caller::rest) b)
      (leafTicks (depth rest) caller.target (flag i 0))
      (leaveTo caller rest (flag i 0) b) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> rfl

-- Stack map at entry to the recursive arm, after its condition.
def suffix (xs : List Ins) := xs.foldr Code.op .stop

def recurBody (j : Nat) := suffix [
  .long 1,.set 6,.get 0,.get 6,.sub,.set 5,.int 1,.call 0,
  .get 5,.call (8+j),.set 4,.get 4,.ret]

def labels : List Label := [⟨.op .unreachable .stop,.op .unreachable .stop⟩]

def leftLocals (i x : Nat) :=
  writeLocal (writeLocal (enter (selection i) (word x)).locals 2 (.i64 (word 0))) 1 (.i32 0)

def arm (i x : Nat) : Frame :=
  ⟨⟨recurBody (1-i),labels⟩,leftLocals i (x+1),[]⟩

def tested (i x : Nat) (v : Val) : Frame :=
  let yes := suffix [.long (1-i),.set 3,.get 3,.ret]
  let no := recurBody (1-i)
  let thenTest := Code.op (.set 1) (.op (.get 1) (.cond yes no (.op .unreachable .stop)))
  ⟨⟨thenTest,[]⟩,writeLocal (enter (selection i) (word x)).locals 2 (.i64 (word 0)),[v]⟩

theorem guard_run (p i) (hi : i < 2) (x) (hx : x+1 < 256) (caller rest b) :
    Follows fromAIR p (inside i (x+1) (caller::rest) b) (quiet (depth rest) 8)
      (.live (arm i x) (caller::rest) b) := by
  have ne : word (x+1) ≠ word 0 := by
    intro eq
    have q := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show x+1 < 2^64 by omega)] at q
  have c : bit (word (x+1) == word 0) = .i32 0 := by simp [bit,ne]
  have : i = 0 ∨ i = 1 := by omega
  have reach : Follows fromAIR p (inside i (x+1) (caller::rest) b) (quiet (depth rest) 5)
      (.live (tested i (x+1) (bit (word (x+1) == word 0))) (caller::rest) b) := by
    rcases this with rfl|rfl <;> rfl
  rw [c] at reach
  exact reach.join (ys := quiet (depth rest) 3) (by rcases this with rfl|rfl <;> rfl)

end RecursiveWasm
