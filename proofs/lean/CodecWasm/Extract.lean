import CodecWasm.Safety

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Codec (Byte)
open Codec.Typed (schedule pointer expected endpoint)

def extract (w : Store) (v : Word) : Option Codec.Bytes := do
  guard (v.toNat < 2^63)
  let ptr := v.toNat / 2^32
  let n := v.toNat % 2^32
  if n = 0 then return []
  guard (n ≤ 5242880 ∧ ptr+n ≤ 65536)
  return List.ofFn (fun i : Fin n => w.page (ptr+i.val))

def observe : VM → Option Codec.Bytes
  | .halt (.returned v) w => extract w v
  | _ => none

theorem initialized {cells : List (Option Byte)} {ys : Codec.Bytes}
    (ok : cells.mapM id = some ys) : cells = ys.map some := by
  induction cells generalizing ys with
  | nil => simp at ok; subst ys; rfl
  | cons x xs ih =>
    cases x <;> cases eq : xs.mapM id <;> simp [eq] at ok
    subst ys
    exact congrArg (List.cons _) (ih eq)

theorem slice {w : Codec.Air.Store} {n : Nat} {ys : Codec.Bytes}
    {buf : Array (Option Byte)} (out : w.output = some buf) (size : n ≤ buf.size)
    (init : (buf.toList.take n).mapM id = some ys) :
    List.ofFn (fun i : Fin n => (memory w).page (w.base+i.val)) = ys := by
  have eq := initialized init
  have lengths := congrArg List.length eq
  simp only [List.length_take,Array.length_toList,Nat.min_eq_left size,List.length_map] at lengths
  apply List.ext_getElem (by simpa using lengths)
  intro i inRange hi
  have h : i < n := by omega
  have item := congrArg (fun l : List (Option Byte) => l[i]?) eq
  simp [h,List.getElem?_eq_getElem hi] at item
  rw [List.getElem_ofFn]
  have ge : 1024 ≤ w.base := Nat.le_add_right ..
  simp [memory,page,show ¬w.base+i < 1024 by omega,show ¬w.base+i < w.base by omega,cell,out,item]

theorem extract_ok {s : State} {v ys} (phase : s.phase = .done v)
    (ok : readResult s = some ys) (space : Space s.world) :
    extract (memory s.world) (word v) = some ys := by
  cases buf : s.world.output with
  | none => simp [readResult,phase,buf] at ok
  | some cells =>
    have h : v < 2^63 ∧ v / 2^32 = s.world.base ∧ v % 2^32 ≤ cells.size := by
      by_cases h : v < 2^63 ∧ v / 2^32 = s.world.base ∧ v % 2^32 ≤ cells.size
      · exact h
      simp [readResult,phase,buf,guard,h] at ok
      contradiction
    have init : (cells.toList.take (v%2^32)).mapM id = some ys := by
      simpa [readResult,phase,buf,guard,h] using ok
    have len := space.2 _ buf
    have eligible : v%2^32 ≤ 5242880 ∧ s.world.base + v%2^32 ≤ 65536 := by omega
    by_cases empty : v%2^32 = 0
    · simp [empty] at init
      simp [extract,exactWord (show v < 2^64 by omega),guard,h.1,empty,init]
    rw [extract,exactWord (show v < 2^64 by omega)]
    simp [guard,h.1,h.2.1,eligible,empty]
    exact slice buf h.2.2 init

end CodecWasm
