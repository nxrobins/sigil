import ReadStartup.Order

namespace ReadStartup
open CsvRead ReadRuntime
open Functional.Wasm (Kind wasmSection name vec kindByte sized profile)

/-- The closed guest has no start or data section. Its one canonical
    function occurs after three imports. No fallback search is needed. -/
def layout (d : Reader) : Bytes :=
  let fn := vec locals (fun t => [1,kindByte t]) ++ body d
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 [4,96,1,127,0,96,1,127,1,127,96,2,127,127,1,126,96,2,127,127,1,126] ++
    wasmSection 2 ([3] ++ name "sigil" ++ name "fuel_decrement" ++ [0,0] ++
      name "sigil" ++ name "alloc" ++ [0,1] ++ name "ffi" ++ name "fs_read" ++ [0,2]) ++
    wasmSection 3 [1,3] ++ wasmSection 4 [1,112,1,1,1] ++
    wasmSection 5 [1,0,1] ++ wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
      name "tool__tool_main" ++ [0,3]) ++
    wasmSection 9 [1,2,0,65,0,11,0,1,3] ++ wasmSection 10 (1 :: sized fn) ++ profile

theorem declared (d) : outer d = layout d ∧
    types[3]? = some ([Kind.i32,.i32],[Kind.i64]) ∧
    types[2]? = types[3]? ∧ imports[2]? = some ("ffi","fs_read",2) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Normal exact-name and i32 parameter paths in find_tool_main and
    execute_ephemeral_inner's parameter mapper. -/
def canonicalPath := [0,1,2,19]
def parameterPath (i : Nat) := [0,if i = 0 then 1 else 2,3,6,7,8]

def asI32 (x : Nat) : Int :=
  let w := x % word
  if w < 2147483648 then w else (w : Int) - word

def param (n i : Nat) := asI32 (if i = 0 then 1024 else n)

/-- Bind the caller's two i32 values to locals 0 and 1. -/
def enter (n : Nat) : Option (Int × Int × Frame) := do
  let f : Frame := ⟨fun i => if i < 2 then param n i else 0,[],[]⟩
  let g ← CsvRead.execute CsvRead.empty arguments f
  let [size,p] := g.stack | none
  return (p,size,{g with stack := []})

theorem typed {n} (small : n ≤ memoryLimit) :
    enter n = call n ∧ param n 0 = 1024 ∧ param n 1 = ↑n := by
  have limited : n < word := by unfold memoryLimit word at *; omega
  have pos : n < 2147483648 := by unfold memoryLimit at *; omega
  have len : param n 1 = ↑n := by simp [param,asI32,Nat.mod_eq_of_lt limited,pos]
  have ptr : param n 0 = 1024 := by rfl
  have eq : (fun i => if i < 2 then param n i else 0) = (CsvRead.initial n).locals := by
    funext i
    by_cases z : i = 0
    · subst i; rfl
    by_cases o : i = 1
    · subst i; exact len
    simp [CsvRead.initial,z,o,show ¬i < 2 by omega]
  refine ⟨?_,ptr,len⟩
  unfold enter
  rw [eq]
  rfl

def operation (h : Host) (r : Request) (m : Memory) : Callback.Operation := fun p n directory => do
  if directory then none else
    let arg ← ReadHelpers.Input.argument m h.arena.size p n
    ReadHelpers.loop h r arg 24 0 .start [.exports] []

def dispatch (h : Host) (r : Request) (m : Memory) : Option Run := do
  let (p,n,_) ← enter r.input.length
  let ans ← Callback.execute Callback.both (operation h r m) p n
  let .done (some x) (some raw) := ans.state | none
  guard (raw = x.exit.raw)
  return x

theorem sent {h : Host} {r m} (pos : Placed h.arena r m) :
    dispatch h r m = some (path h r) := by
  have small : r.input.length ≤ memoryLimit := Nat.le_trans (Nat.le_add_left _ _) pos.fits
  have same : operation h r m 1024 r.input.length false = some (path h r) :=
    (ReadHelpers.same_host pos 24).trans (executes pos)
  simp [dispatch,(typed small).1,call_args,Callback.complete,Callback.answer,
    Callback.finish,same,guard]

end ReadStartup
