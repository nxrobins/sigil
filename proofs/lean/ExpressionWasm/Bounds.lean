import ExpressionWasm.Link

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

-- A potential for each block, in machine steps. The inequalities
-- check the whole graph, including the large straight-line trailer.
def scale : Guest → Nat
  | .interpreter => 45
  | .compiler => 100

def offsets : Guest → List Nat
  | .interpreter =>
    [81,40,76,48,27,53,2,15,14,6,33,42,2,47,46,36,59,72,25,62,14,2,56,55,45,68,81,20,
     73,21,65,22,57,23,49,24,41,33,2,6,30,42,36,2,32,55,67,57,51,50,8,38,37,29,17,16]
  | .compiler =>
    [468,421,512,512,312,489,2,300,299,289,316,380,354,384,445,2,481,480,468,472,442,
     442,429,2,464,463,446,455,435,2,447,504,2]

def offset (t : Guest) (i : Nat) := (offsets t)[i]?.getD 0

def allowance (t : Guest) : Phase → Nat
  | .live i => offset t i
  | _ => 0

def potential (t : Guest) (s : State) := allowance t s.phase + scale t * s.world.fuel

def remaining (t : Guest) : Exit → Nat
  | .ret _ => 0
  | .jump j => offset t j
  | .loop _ j k | .branch _ j k _ => max (offset t j) (offset t k)

def rebate (t : Guest) : Exit → Nat
  | .loop .. => scale t
  | _ => 0

def sufficient (t : Guest) (i : Nat) (b : Block) (h : Hint) :=
  let n := (b.meter.ops.flatMap emit).length
  decide (n ≤ offset t i ∧
    n + exitMax h b.exit + remaining t b.exit ≤ offset t i + rebate t b.exit)

theorem budget_table (t) :
    (List.range (reference t).blocks.length).all (fun i =>
      (reference t).blocks[i]?.any fun b => (layout t)[i]?.any (sufficient t i b)) = true := by
  cases t <;> decide +kernel

theorem transfer_bound (t s e) :
    (finish s e).world.fuel = s.world.fuel ∧
    allowance t (finish s e).phase ≤ remaining t e := by
  rcases s with ⟨ph,r,w⟩
  cases ph <;> cases e <;> simp only [finish,remaining]
  all_goals repeat' split
  all_goals simp [allowance,invalid,BufferCore.World.send]
  all_goals omega

theorem rebate_paid (t) (s : State) (b : Block) (k)
    (live : (b.meter.ops.foldl exec s).phase = .live k) :
    scale t * (b.meter.ops.foldl exec s).world.fuel + rebate t b.exit ≤
      scale t * s.world.fuel := by
  have prior := progress_ops s b.ops
  rcases b with ⟨ops,e⟩
  cases e <;> try exact Nat.mul_le_mul_left _ prior
  simp only [Block.meter,List.foldl_append,List.foldl_cons,List.foldl_nil,
    charge,exec,BufferCore.exec] at live ⊢
  generalize h : ops.foldl exec s = a at *
  cases a with | mk ph regs w =>
    cases ph <;> try contradiction
    simp only at live ⊢
    split at live
    · contradiction
    rename_i free
    rw [if_neg free]
    change scale t * (w.fuel-1) + scale t ≤ _
    rw [←Nat.mul_succ]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (by simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr free)]) prior


theorem accounted {t i b h} (ok : sufficient t i b h = true) (s : State) :
    cost b.meter h s + potential t (unitStep s false b.meter) ≤
      offset t i + scale t * s.world.fuel := by
  simp only [sufficient,decide_eq_true_eq] at ok
  have ex : b.meter.exit = b.exit := by rcases b with ⟨ops,e⟩;cases e <;> rfl
  let a := b.meter.ops.foldl exec s
  change (b.meter.ops.flatMap emit).length + exitCost h b.meter.exit a +
    potential t (finish a b.meter.exit) ≤ _
  rw [ex,potential,(transfer_bound t a b.exit).1]
  have maximum := exit_bound h b.exit a
  have jump := (transfer_bound t a b.exit).2
  cases ph : a.phase with
  | live k =>
    have paid : scale t * a.world.fuel + rebate t b.exit ≤ scale t * s.world.fuel :=
      rebate_paid t s b k ph
    omega
  | _ =>
    have le : scale t * a.world.fuel ≤ scale t * s.world.fuel :=
      Nat.mul_le_mul_left _ (progress_ops s b.meter.ops)
    simp only [exitCost,finish,ph,allowance]
    omega

theorem decrease (t : Guest) (s : State) :
    ticks (reference t).meter (layout t) s +
      potential t (tick (reference t).meter false s) ≤ potential t s := by
  rcases s with ⟨ph,r,w⟩
  cases ph <;> try simp [ticks,tick]
  rename_i i
  cases read : (reference t).blocks[i]? with
  | none =>
    simp [Program.meter,read,invalid,potential,allowance]
  | some blk =>
    have mem : i < (reference t).blocks.length := (List.getElem?_eq_some_iff.mp read).choose
    have row := List.all_eq_true.mp (budget_table t) i (List.mem_range.mpr mem)
    cases link : (layout t)[i]? <;> simp only [read,link,Option.any] at row
    · contradiction
    simp only [Program.meter,List.getElem?_map,read,Option.map]
    exact accounted row _

theorem total_time (t xs b k) :
    time t xs b k + potential t (trace t xs b k) ≤ offset t 0 + scale t*b := by
  induction k with
  | zero => rw [time,Nat.zero_add]; exact Nat.le_refl _
  | succ k ih =>
    rw [time,next_state,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (decrease t _) _) ih

theorem exact_bound (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b) :
    finishTime t xs b ≤ offset t 0 + scale t * min (fee t xs) b := by
  have h := total_time t xs b (duration t xs b)
  change finishTime t xs b + potential t (lastState t xs b) ≤ _ at h
  unfold potential at h
  by_cases ge : fee t xs ≤ b
  · have endEq := outcome t hx b
    dsimp only at endEq
    rw [if_pos ge] at endEq
    obtain ⟨v,_,_,_,left⟩ := endEq
    unfold terminalWorld at left
    rw [left] at h
    have bal := congrArg (scale t * ·) (Nat.sub_add_cancel ge)
    rw [Nat.mul_add] at bal
    rw [Nat.min_eq_left ge]
    omega
  rw [Nat.min_eq_right (by omega)]
  omega


def maximum : Guest → Nat
  | .interpreter => 3496221
  | .compiler => 910668

theorem uniform (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b) :
    finishTime t xs b ≤ maximum t := by
  have small : (bytes xs).length ≤ bound := by simpa [bytes] using hx
  apply Nat.le_trans (exact_bound t hx b)
  cases t with
  | interpreter =>
    have upper : fee .interpreter xs ≤ 77692 := (ExpressionInterpreter.bounded_fee small).2.1
    change 81 + 45 * min (fee .interpreter xs) b ≤ 3496221
    omega
  | compiler =>
    have upper : fee .compiler xs ≤ 9102 := (ExpressionCompiler.limit small).2
    change 468 + 100 * min (fee .compiler xs) b ≤ 910668
    omega

end ExpressionWasm
