import CodecWasm.Machine

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Functional.Wasm (Kind)
open Codec (Byte)

def value (t n : Nat) : Val :=
  if t = 0 then .i64 (word n) else if t = 1 then .i32 (if n = 0 then 0 else 1) else .i32 0

def locals (ts : List Nat) (r : Regs) : Locals := fun i =>
  ts[i]?.map fun t => value t ((r i).getD 0)

def cell (out : Option (Array (Option Byte))) (i : Nat) : Byte :=
  (out.bind fun ys => ys[i]?.join).getD 0

def page (w : Codec.Air.Store) (a : Nat) : Byte :=
  if a < 1024 then 0 else
  if a < w.base then w.input[a-1024]?.getD 0 else cell w.output (a-w.base)

def memory (w : Codec.Air.Store) : Store :=
  ⟨page w,w.base + (w.output.map Array.size).getD 0,w.credit,w.log⟩

def image (ts : List Nat) (p : PC) (s : State) : VM :=
  match s.phase with
  | .live _ => .live p (locals ts s.regs) [] (memory s.world)
  | .done v => .halt (.returned (word v)) (memory s.world)
  | .exhausted => .halt .exhausted (memory s.world)
  | .fault | .noSpace => .halt .trap (memory s.world)

theorem image_store (ts p s) : (image ts p s).store = memory s.world := by
  unfold image
  split <;> rfl

theorem local_read {ts : List Nat} {i : Nat} {t r u} (slot : ts[i]? = some t)
    (get : r i = some u) : locals ts r i = some (value t u) := by simp [locals,slot,get]

theorem change_slot {ts : List Nat} {i : Nat} {t} (slot : ts[i]? = some t)
    (r : Regs) (u : Nat) :
    writeLocal (locals ts r) i (value t u) = locals ts (put r i u) := by
  funext j
  by_cases same : j = i <;> simp [locals,same,slot,put,writeLocal]

def initialLocals (xs : Array Byte) (ls : List Kind) : Locals
  | 0 => some (.i64 (word 1024))
  | 1 => some (.i64 (word xs.size))
  | i+2 => ls[i]?.map zero

def beginAt (b : Body) (xs : Array Byte) (budget : Nat) : VM :=
  .live ⟨b.code,[]⟩ (initialLocals xs b.locals) [] (install xs budget)

theorem initial_locals (ts : List Nat) (xs : Array Byte) (b : Nat) :
    initialLocals xs (ts.map kind) = locals (0::0::ts) (begin xs b).regs := by
  funext i
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    simp [initialLocals,locals,begin,put]
    cases ts[i]? with
    | none => rfl
    | some n =>
      match n with
      | 0 | 1 | _+2 => rfl

theorem initial_store (xs : Array Byte) (b : Nat) :
    install xs b = memory (begin xs b).world := by
  simp [install,begin,memory,Codec.Air.Store.base]
  funext i
  simp [page,Codec.Air.Store.base]
  split <;> try rfl
  split <;> try rfl
  rw [Array.getElem?_eq_none (by omega)]
  rfl

theorem exactWord {n : Nat} (h : n < 2^64) : (word n).toNat = n := by
  exact Nat.mod_eq_of_lt h

theorem narrow {a : Nat} (h : a ≤ 65536) :
    ((word a).truncate 32).toNat = a := by
  rw [BitVec.truncate,BitVec.toNat_setWidth,exactWord (by omega),Nat.mod_eq_of_lt (by omega)]

theorem widen {a : Nat} (h : a ≤ 65536) :
    (BitVec.ofNat 32 a).zeroExtend 64 = word a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^32 by omega),Nat.mod_eq_of_lt (by omega),exactWord (by omega)]

end CodecWasm
