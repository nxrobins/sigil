import BufferCore.Profile

/- Snapshot declared registers periodically for executable controls. Reads
   outside the declared set keep their original values. -/
namespace BufferCore

def refresh (p : Program) (s : State) : State :=
  let xs := Array.ofFn (n := p.types.length) (fun i => s.regs i.val)
  {s with regs := fun i => if h : i < p.types.length then xs[i]'(by simp [xs,h]) else s.regs i}

theorem refresh_eq (p : Program) (s : State) : refresh p s = s := by
  unfold refresh
  cases s
  simp only [State.mk.injEq, true_and, and_true]
  funext i
  split <;> simp_all

def quick (p : Program) (m : Bool) : Nat → State → State
  | 0, s => s
  | n+1, s =>
    let t := step p m s
    quick p m n (if n%16 = 0 then refresh p t else t)

theorem quick_eq (p : Program) (m : Bool) (n : Nat) (s : State) :
    quick p m n s = run p m n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [quick,run,refresh_eq,ite_self,ih]

end BufferCore
