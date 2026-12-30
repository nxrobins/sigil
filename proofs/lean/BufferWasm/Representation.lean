import BufferWasm.Machine
import BufferCore.Profile

namespace BufferWasm
open BufferCore
open Functional.Wasm (Kind)

def kind : Ty → Kind
  | .num => .i64
  | .flag | .unit => .i32

-- Flags are observed only as conditions. No arithmetic or address
-- conversion may use one as a word.
def value : Ty → Word → Val
  | .num,u => .i64 u
  | .flag,u => .i32 (if u = 0 then 0 else 1)
  | .unit,_ => .i32 0

def locals (ts : List Ty) (r : Regs) : Locals := fun i =>
  ts[i]?.map fun t => value t ((r i).getD 0)

def memory (w : World) : Store :=
  ⟨fun a => (w.heap.cells a).getD 0,w.heap.top,w.fuel,w.log⟩

def image (ts : List Ty) (p : PC) (s : State) : VM :=
  match s.phase with
  | .live _ => .live p (locals ts s.regs) [] (memory s.world)
  | .done v => .halt (.returned v) (memory s.world)
  | .refused => .halt .exhausted (memory s.world)
  | .invalid | .noSpace => .halt .trap (memory s.world)

theorem image_store (ts p s) : (image ts p s).store = memory s.world := by
  unfold image
  split <;> rfl

theorem local_read {ts : List Ty} {i : Nat} {t r u} (slot : ts[i]? = some t)
    (get : r i = some u) : locals ts r i = some (value t u) := by simp [locals,slot,get]

theorem exists_slot {ts : List Ty} {i : Nat} {t} (slot : ts[i]? = some t)
    (r : Regs) : (locals ts r i).isSome = true := by simp [locals,slot]

theorem change_slot {ts : List Ty} {i : Nat} {t} (slot : ts[i]? = some t)
    (r : Regs) (u : Word) :
    writeLocal (locals ts r) i (value t u) = locals ts (put r i u) := by
  funext j
  by_cases same : j = i
  · simp [locals,same,slot,put,writeLocal]
  · simp [locals,same,put,writeLocal]

def initialLocals (xs : Array UInt8) (ls : List Kind) : Locals
  | 0 => some (.i64 (word 1024))
  | 1 => some (.i64 (word xs.size))
  | i+2 => ls[i]?.map fun t => match t with
    | .i64 => .i64 0
    | .i32 => .i32 0

def beginAt (b : Body) (xs : Array UInt8) (budget : Nat) : VM :=
  .live ⟨b.code,[]⟩ (initialLocals xs b.locals) [] (install xs budget)

theorem initial_locals (ts : List Ty) (xs : Array UInt8) :
    initialLocals xs (ts.map kind) = locals (.num::.num::ts) (args xs) := by
  funext i
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    simp only [initialLocals,locals,List.getElem?_map,List.getElem?_cons_succ]
    cases ts[i]? with
    | none => rfl
    | some t => cases t <;> rfl

theorem initial_store (xs : Array UInt8) (b : Nat) :
    install xs b = memory (.start xs b) := by
  simp only [install,memory,World.start,Heap.start,base,Store.mk.injEq,and_true]
  funext i
  split <;> rfl

theorem narrow (u : Word) (h : u.toNat ≤ 65536) :
    (u.truncate 32).toNat = u.toNat := by
  rw [BitVec.truncate,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem widen (a : Nat) (h : a ≤ 65536) :
    (BitVec.ofNat 32 a).zeroExtend 64 = word a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^32 by omega),Nat.mod_eq_of_lt (by omega),word_exact h]

theorem read_page {w : World} {a : Nat} {v : UInt8} (ok : w.heap.read a = some v) :
    (memory w).page a = v ∧ (memory w).read a = memory (w.load a v) := by
  have got : (memory w).page a = v := by simp [memory,(read_exact ok).2.2]
  exact ⟨got,by rw [Store.read,got]; rfl⟩

theorem write_page (w : World) (a : Nat) (v : UInt8) :
    (memory w).write a v = memory (w.store a v) := by
  simp only [memory,Store.write,World.store,Heap.write,Store.mk.injEq,and_true]
  funext i
  split <;> rfl

theorem grow_page {w : World} {n h} (ok : w.heap.reserve n = some h) :
    (memory w).alloc n = memory (w.grow n h) := by
  obtain ⟨_,top,_,cells,_⟩ := reserve_exact ok
  simp [memory,Store.alloc,World.grow,top,cells]

end BufferWasm
