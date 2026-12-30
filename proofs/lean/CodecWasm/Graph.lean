import CodecWasm.Control

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def opOK (ts : List Nat) (o : Op) := o == .pay || o.ok ts 2

def price (ops : List Op) := (ops.map work).sum

def cost (b : Block) (h : Hint) := price b.ops + exitCost h b.exit

def checkBlock (p : Fn) (l : Layout) (limit i : Nat) : Bool :=
  match p.blocks[i]?,l[i]? with
  | some b,some h =>
    b.ops.all (opOK p.slots) && b.exit.ok p.slots p.blocks.length &&
      exitCheck p l h b.exit && decide (cost b h ≤ limit)
  | _,_ => false

def verify (p : Fn) (l : Layout) (limit : Nat) (b : Body) : Bool :=
  decide (p.slots = 0 :: 0 :: p.slots.drop 2 ∧
    b.locals = (p.slots.drop 2).map kind ∧ l.length = p.blocks.length) &&
    target p l 0 ⟨b.code,[]⟩ && (List.range p.blocks.length).all (checkBlock p l limit)

theorem start {p l b limit} (ok : verify p l limit b = true) (xs budget) :
    beginAt b xs budget = project p l (begin xs budget) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tys,ls,_⟩,code⟩,_⟩ := ok
  unfold beginAt
  rw [ls,initial_store,initial_locals _ _ budget,←tys]
  simp only [project,position,image,begin,atTarget code]

theorem block_ok {p l limit b i z} (ok : verify p l limit b = true)
    (read : p.blocks[i]? = some z) :
    ∃ h : Hint, dest p l i = codeFor z.ops h.tail ∧ z.ops.all (opOK p.slots) = true ∧
      z.exit.ok p.slots p.blocks.length = true ∧ exitCheck p l h z.exit = true ∧
      cost z h ≤ limit := by
  have mem : i < p.blocks.length := (List.getElem?_eq_some_iff.mp read).choose
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr mem)
  cases hint : l[i]? <;> simp only [checkBlock,read,hint] at checked
  · contradiction
  rename_i h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  exact ⟨h,by simp [dest,atBlock,read,hint],checked.1.1.1,checked.1.1.2,checked.1.2,checked.2⟩

end CodecWasm
