import CodecTyped.Direct

namespace Codec.Typed.Direct
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Read back a successful evaluation without relying on an initial value
-- for any stack position. An exhausted or faulted prefix cannot recover.
theorem intermediate {t r w ops more s u}
    (eq : eval t ⟨.live 0,r,w⟩ (ops ++ more) = ⟨.live 0,s,u⟩) :
    ∃ a b, eval t ⟨.live 0,r,w⟩ ops = ⟨.live 0,a,b⟩ ∧
      eval t ⟨.live 0,a,b⟩ more = ⟨.live 0,s,u⟩ := by
  have splitEq : eval t (eval t ⟨.live 0,r,w⟩ ops) more = ⟨.live 0,s,u⟩ := by
    simpa only [eval,List.foldl_append] using eq
  generalize eval t ⟨.live 0,r,w⟩ ops = z at splitEq
  obtain ⟨phase,p,v⟩ := z
  have keep (q y : State) (k : List Op) (h : eval t q k = y)
      (live : y.phase = .live 0) : q.phase = .live 0 := by
    induction k generalizing q with
    | nil => exact (congrArg State.phase h).trans live
    | cons x k ih =>
      have mid := ih (perform (target t) false q x) h
      obtain ⟨a,f,g⟩ := q
      change a = .live 0
      cases a <;> try contradiction
      rename_i i
      change (act _ _ _).phase = _ at mid
      unfold act at mid
      repeat' first | exact mid | contradiction | dsimp only [fault,charge] at mid | split at mid
  have z := keep _ _ _ splitEq rfl
  change phase = _ at z
  subst phase
  exact ⟨p,v,rfl,splitEq⟩

theorem binary {t r w op d i j s u}
    (h : eval t ⟨.live 0,r,w⟩ [.bin op d i j] = ⟨.live 0,s,u⟩) :
    ∃ x y z, r i = some x ∧ r j = some y ∧ compute op x y = some z ∧
      s = put r d z ∧ u = w := by
  cases a : r i <;> cases b : r j <;> simp [eval,perform,act,evaluate,a,b,fault] at h
  rename_i x y
  cases e : compute op x y <;> simp [e] at h
  exact ⟨_,_,_,rfl,rfl,e,h.1.symm,h.2.symm⟩

theorem load {t r w d i s u}
    (h : eval t ⟨.live 0,r,w⟩ [.load d i] = ⟨.live 0,s,u⟩) :
    ∃ ptr byte, r i = some ptr ∧ ptr ≥ 1024 ∧ w.input[ptr-1024]? = some byte ∧
      s = put r d byte.val ∧ u = {w with log := .read ptr byte :: w.log} := by
  cases a : r i <;> simp [eval,perform,act,a,fault] at h
  rename_i ptr
  split at h
  · rename_i off
    cases read : w.input[ptr-1024]? <;> simp [read] at h
    exact ⟨_,_,rfl,off,read,h.1.symm,h.2.symm⟩
  simp at h

theorem alloc {t r w d i s u}
    (h : eval t ⟨.live 0,r,w⟩ [.alloc d i] = ⟨.live 0,s,u⟩) :
    ∃ n, r i = some n ∧ w.output = none ∧ 1024+w.input.size+n ≤ 65536 ∧
      s = put r d (1024+w.input.size) ∧
      u = {w with output := some (Array.replicate n none)
                  log := .alloc (1024+w.input.size) n :: w.log} := by
  cases a : r i <;> cases b : w.output <;> simp [eval,perform,act,a,b,fault,Store.base] at h
  split at h
  · rename_i room
    simp only [State.mk.injEq,true_and] at h
    exact ⟨_,rfl,rfl,room,h.1.symm,h.2.symm⟩
  simp at h

theorem call {t r w d i s u}
    (h : eval t ⟨.live 0,r,w⟩ [.pay,.call d 0 i] = ⟨.live 0,s,u⟩) :
    ∃ n, r i = some n ∧ w.credit > 0 ∧ n < domain t ∧
      s = put r d (summary t n) ∧
      u = {w with credit := w.credit-1
                  log := .call n (summary t n) :: .debit :: w.log} := by
  by_cases zero : w.credit = 0
  · simp [eval,perform,act,charge,zero] at h
  cases a : r i <;> simp [eval,perform,act,charge,zero,a,same_helper,agree,spec,checkedCall,fault] at h
  rename_i n
  by_cases range : n < domain t <;> simp [range] at h
  exact ⟨n,rfl,by omega,range,h.1.symm,h.2.symm⟩

def compound : Expr → Prop
  | .get .. => False
  | _ => True

def Resolved (t : Tool) (env : Env) (w : Store) (e : Expr) (result : Option Nat) (u : Store) :=
  (∀ n, result = some n → Read t env w e n u) ∧
  (compound e → ∃ n, result = some n)

theorem complete {t env w u e n result} (ok : Read t env w e n u)
    (done : result = some n) : Resolved t env w e result u := by
  subst result
  exact ⟨fun _ h => Option.some.inj h ▸ ok,fun _ => ⟨n,rfl⟩⟩

theorem read_root {t env w e r s u d dst}
    (init : named env r)
    (done : eval t ⟨.live 0,r,w⟩ (e.events d dst) = ⟨.live 0,s,u⟩) :
    Unchanged d dst r s ∧ Resolved t env w e (s (after e dst)) u := by
  induction e generalizing d dst r w s u with
  | num n =>
    by_cases small : n < 2^63
    · simp [eval,Expr.events,perform,act,evaluate,small] at done
      obtain ⟨rfl,rfl⟩ := done
      exact ⟨protect (fun _ _ => rfl) _ _,complete (.num small) (by simp [after,put])⟩
    simp [eval,Expr.events,perform,act,evaluate,small,fault] at done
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
    exact complete (.bin lx (rb.1 v qv) computed) (by simp [after,put])
  | load a ih =>
    rw [Expr.events] at done
    obtain ⟨p,y,ea,last⟩ := intermediate done
    obtain ⟨ptr,byte,get,off,ok,rfl,rfl⟩ := load last
    obtain ⟨fa,ra⟩ := ih init ea
    rw [location] at ra
    exact ⟨protect (stack fa) _ _,
      complete (.load (ra.1 ptr get) off ok) (by simp [after,put])⟩
  | alloc a ih =>
    rw [Expr.events] at done
    obtain ⟨p,y,ea,last⟩ := intermediate done
    obtain ⟨n,get,empty,room,rfl,rfl⟩ := alloc last
    obtain ⟨fa,ra⟩ := ih init ea
    rw [location] at ra
    exact ⟨protect (stack fa) _ _,
      complete (.alloc (ra.1 n get) empty room) (by simp [after,put])⟩
  | call a ih =>
    rw [Expr.events] at done
    obtain ⟨p,y,ea,last⟩ := intermediate done
    obtain ⟨n,get,budget,ok,rfl,rfl⟩ := call last
    obtain ⟨fa,ra⟩ := ih init ea
    rw [location] at ra
    exact ⟨protect (stack fa) _ _,
      complete (.call (ra.1 n get) budget ok) (by simp [after,put])⟩

theorem read_expr {t env w e r s u d} (init : named env r)
    (done : eval t ⟨.live 0,r,w⟩ (value d e) = ⟨.live 0,s,u⟩) :
    Stable d r s ∧ Resolved t env w e (s (e.place d)) u := by
  obtain ⟨h,ok⟩ := read_root init (e := e) (d := d) (dst := temp d) done
  rw [location] at ok
  exact ⟨stack h,ok⟩

end Codec.Typed.Direct
