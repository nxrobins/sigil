import ExpressionWasm.First

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Expressions (bound)
open ExpressionTyped (duration fee steps cap instanceAt terminal limit stabilized)

open BufferCore (strip spent)
open ExpressionCompiler (terminal_choice replayHeap)

-- The host reads the concrete page, not the initialized-cell map.
def extract (w : Store) (v : Word) : Option Expressions.Bytes := do
  guard (v.toNat < 2^63)
  let a := v.toNat / 2^32
  let n := v.toNat % 2^32
  if n = 0 then return []
  guard (n ≤ 5242880 ∧ a+n ≤ 65536)
  return (List.range n).map (fun j => (w.page (a+j)).toBitVec)

def observe : VM → Option Expressions.Bytes
  | .halt (.returned v) w => extract w v
  | _ => none

theorem slice_exact {w : World} {a : Nat} {js : List Nat} {ys : Expressions.Bytes}
    (h : js.mapM (fun j => (w.heap.read (a+j)).map UInt8.toBitVec) = some ys) :
    js.map (fun j => ((memory w).page (a+j)).toBitVec) = ys := by
  induction js generalizing ys with
  | nil => simpa using h
  | cons j js ih =>
    rw [List.mapM_cons] at h
    cases get : w.heap.read (a+j) <;> simp [get] at h
    cases rest : js.mapM (fun j => (w.heap.read (a+j)).map UInt8.toBitVec) <;>
      simp [rest] at h
    rw [←h,List.map_cons,ih rest,(BufferWasm.read_page (w := w) get).1]

theorem extract_ok {s : State} {ys} (h : readBack s = some ys) :
    ∃ v, s.phase = .done v ∧ extract (memory s.world) v = some ys := by
  cases ph : s.phase <;> simp only [readBack,ph] at h <;> try contradiction
  rename_i v
  refine ⟨v,rfl,?_⟩
  simp only [guard] at h
  by_cases a : v.toNat < 2^63
  · by_cases n : v.toNat % 2^32 = 0
    · simp [a,n] at h
      split at h <;> simp [failure] at h
      simp [extract,a,n,guard,←h]
    by_cases room : v.toNat % 2^32 ≤ 5242880 ∧
          v.toNat / 2^32 + v.toNat % 2^32 ≤ 65536
    · simp only [a,room,↓reduceIte,bind,pure,Option.bind] at h
      simp only [extract,guard,a,n,room,↓reduceIte,bind,pure,Option.bind]
      exact congrArg some (slice_exact h)
    simp [a,room,failure] at h
  simp [a,failure] at h

def terminalWorld (t xs b) := (lastState t xs b).world

theorem outcome (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b) :
    let w := terminalWorld t xs b
    if fee t xs ≤ b then
      ∃ v, final t xs b = .halt (.returned v) (memory w) ∧
        extract (memory w) v = some (spec t xs) ∧
        ExpressionTyped.Direct.checkedAt t xs b (duration t xs b) v w ∧
        w.fuel = b-fee t xs
    else
      let prior := strip (fee t xs-b) (ExpressionTyped.settled t xs).world.log
      final t xs b = .halt .exhausted (memory w) ∧ w.fuel = 0 ∧
        w.log = .refused :: prior ∧ spent prior = b ∧ w.heap = replayHeap xs prior := by
  intro w
  have atCap : lastState t xs b = trace t xs b (cap t xs) :=
    terminal t hx b (Nat.le_refl _)
  have valid := instanceAt t hx
  split
  · rename_i paid
    obtain ⟨_,_,left,out⟩ := valid.funded b paid 0
    rw [←atCap] at left out
    obtain ⟨v,ph,result⟩ := extract_ok out
    refine ⟨v,?_,result,?_,left⟩
    · simp only [final,project,image,ph];rfl
    rw [ExpressionTyped.Direct.checked_iff,ExpressionTyped.Direct.direct_air
      (ExpressionTyped.connected t)]
    exact ⟨ph,rfl⟩
  rename_i low
  have short := Nat.lt_of_not_ge low
  obtain ⟨ph,zero,log⟩ := valid.short b short 0
  obtain ⟨heap,charged,_⟩ := ExpressionCompiler.denied_heap valid short 0
  rw [Nat.add_zero,←atCap] at ph zero log heap
  exact ⟨by simp only [final,project,image,ph]; rfl,zero,log,charged,heap⟩

theorem seen (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n ys) :
    observe (run t xs b n) = some ys ↔
      fee t xs ≤ b ∧ finishTime t xs b ≤ n ∧ ys = spec t xs := by
  by_cases late : finishTime t xs b ≤ n
  · rw [finite t hx b n late]
    have result := outcome t hx b
    dsimp only at result
    split at result
    · rename_i paid
      obtain ⟨v,eq,out,_⟩ := result
      simp [eq,observe,out,paid,late,eq_comm]
    · rename_i low
      simp [result.1,observe,low]
  have live : Running (run t xs b n) := no_early t hx b _ n (Nat.lt_of_not_ge late)
  simp only [late,false_and,and_false,iff_false]
  cases eq : run t xs b n with
  | live => simp [observe]
  | halt => exact False.elim (live _ _ eq)

end ExpressionWasm
