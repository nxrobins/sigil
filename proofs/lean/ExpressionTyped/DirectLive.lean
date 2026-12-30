import ExpressionTyped.Direct
import ExpressionTyped.Rename

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Direct

-- Read back a successful evaluation without relying on an initial value
-- for any stack position. An exhausted or faulted prefix cannot recover.
theorem intermediate {r w ops more s u}
    (eq : eval ⟨.live 0,r,w⟩ (ops ++ more) = ⟨.live 0,s,u⟩) :
    ∃ a b, eval ⟨.live 0,r,w⟩ ops = ⟨.live 0,a,b⟩ ∧
      eval ⟨.live 0,a,b⟩ more = ⟨.live 0,s,u⟩ := by
  have splitEq : eval (eval ⟨.live 0,r,w⟩ ops) more = ⟨.live 0,s,u⟩ := by
    simpa only [eval,List.foldl_append] using eq
  generalize eval ⟨.live 0,r,w⟩ ops = z at splitEq
  obtain ⟨phase,p,v⟩ := z
  have keep (q y : State) (k : List Op) (h : eval q k = y)
      (live : y.phase = .live 0) : q.phase = .live 0 := by
    induction k generalizing q with
    | nil => exact (congrArg State.phase h).trans live
    | cons x k ih =>
      have mid := ih (exec q x) h
      obtain ⟨a,f,g⟩ := q
      change a = .live 0
      cases a with
      | live i =>
        cases x with
        | base op =>
          cases op <;> simp only [exec,BufferCore.exec] at mid
          all_goals repeat' first | exact mid | contradiction | split at mid
        | extra =>
          simp only [exec] at mid
          split at mid <;> first | exact mid | contradiction
      | _ => rw [still (by simp)] at mid;contradiction
  have z := keep _ _ _ splitEq rfl
  change phase = _ at z
  subst phase
  exact ⟨p,v,rfl,splitEq⟩

theorem binary {r w op d i j s u}
    (h : eval ⟨.live 0,r,w⟩ [emitOp d i j op] = ⟨.live 0,s,u⟩) :
    ∃ x y z, r i = some x ∧ r j = some y ∧ compute op x y = some z ∧
      s = put r d z ∧ u = w := by
  cases a : r i <;> cases b : r j <;> simp [eval,binary_step,a,b] at h
  rename_i x y
  cases e : compute op x y <;> simp [e] at h
  exact ⟨_,_,_,rfl,rfl,e,h.1.symm,h.2.symm⟩

theorem load {r w d i s u}
    (h : eval ⟨.live 0,r,w⟩ [.base (.load d i)] = ⟨.live 0,s,u⟩) :
    ∃ ptr byte, r i = some ptr ∧ w.heap.read ptr.toNat = some byte ∧
      s = put r d (word byte.toNat) ∧ u = w.load ptr.toNat byte := by
  cases a : r i <;> simp [eval,exec,BufferCore.exec,a,invalid] at h
  rename_i ptr
  cases read : w.heap.read ptr.toNat <;> simp [read,assign] at h
  exact ⟨_,_,rfl,read,h.1.symm,h.2.symm⟩

theorem alloc {r w d i s u}
    (h : eval ⟨.live 0,r,w⟩ [.base (.alloc d i)] = ⟨.live 0,s,u⟩) :
    ∃ n heap, r i = some n ∧ w.heap.reserve n.toNat = some heap ∧
      s = put r d (word w.heap.top) ∧ u = w.grow n.toNat heap := by
  cases a : r i <;> simp [eval,exec,BufferCore.exec,a,invalid] at h
  rename_i n
  cases room : w.heap.reserve n.toNat <;> simp [room,assign] at h
  exact ⟨_,_,rfl,room,h.1.symm,h.2.symm⟩

def compound : Expr → Prop
  | .get .. => False
  | _ => True

def Resolved (env : Env) (w : World) (e : Expr) (result : Option Word) (u : World) :=
  (∀ n, result = some n → Read env w e n u) ∧
  (compound e → ∃ n, result = some n)

theorem complete {env w u e n result} (ok : Read env w e n u)
    (done : result = some n) : Resolved env w e result u := by
  subst result
  exact ⟨fun _ h => Option.some.inj h ▸ ok,fun _ => ⟨n,rfl⟩⟩

theorem read_root {env w e r s u d dst}
    (init : named env r)
    (done : eval ⟨.live 0,r,w⟩ (e.events d dst) = ⟨.live 0,s,u⟩) :
    Unchanged d dst r s ∧ Resolved env w e (s (after e dst)) u := by
  induction e generalizing d dst r w s u with
  | num n =>
    simp [eval,Expr.events,exec,BufferCore.exec,assign] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨protect (fun _ _ => rfl) _ _,complete .num (by simp [after,BufferCore.put])⟩
  | get x cs =>
    cases done
    refine ⟨fun _ _ _ => rfl,?_,fun h => False.elim h⟩
    intro n eq
    exact .var ((init _).symm.trans eq)
  | bin op a b left right =>
    rw [Expr.events,List.append_assoc] at done
    obtain ⟨p,y,ea,tail⟩ := intermediate done
    obtain ⟨q,z,eb,last⟩ := intermediate tail
    obtain ⟨x,v,n,px,qv,computed,rfl,rfl⟩ := binary last
    obtain ⟨fa,ra⟩ := left init ea
    obtain ⟨fb,rb⟩ := right (stable_name (stack fa) init) eb
    rw [location] at ra rb
    have lx := ra.1 x (((stack fb) _ (place_ok a _)).symm.trans px)
    refine ⟨protect (preserve (stack fa) (stack fb)) _ _,?_⟩
    exact complete (.bin lx (rb.1 v qv) computed) (by simp [after,BufferCore.put])
  | load a ih =>
    rw [Expr.events] at done
    obtain ⟨p,y,ea,last⟩ := intermediate done
    obtain ⟨ptr,byte,get,ok,rfl,rfl⟩ := load last
    obtain ⟨fa,ra⟩ := ih init ea
    rw [location] at ra
    exact ⟨protect (stack fa) _ _,
      complete (.load (ra.1 ptr get) ok) (by simp [after,BufferCore.put])⟩
  | alloc a ih =>
    rw [Expr.events] at done
    obtain ⟨p,y,ea,last⟩ := intermediate done
    obtain ⟨n,_,get,room,rfl,rfl⟩ := alloc last
    obtain ⟨fa,ra⟩ := ih init ea
    rw [location] at ra
    exact ⟨protect (stack fa) _ _,
      complete (.alloc (ra.1 n get) room) (by simp [after,BufferCore.put])⟩

theorem read_expr {env w e r s u d} (init : named env r)
    (done : eval ⟨.live 0,r,w⟩ (value d e) = ⟨.live 0,s,u⟩) :
    Stable d r s ∧ Resolved env w e (s (e.place d)) u := by
  obtain ⟨h,ok⟩ := read_root init (e := e) (d := d) (dst := temp d) done
  rw [location] at ok
  exact ⟨stack h,ok⟩

end Direct

end ExpressionTyped
