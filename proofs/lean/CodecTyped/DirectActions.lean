import CodecTyped.DirectLive

namespace Codec.Typed.Direct
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def update (env : Env) (x : Key) (v : Nat) : Env :=
  fun y => if y = x then some v else env y

def stored (w : Store) (buf : Array (Option Byte)) (ptr n : Nat) : Store :=
  let byte := Fin.ofNat 256 n
  {w with output := some (buf.setIfInBounds (ptr - (1024+w.input.size)) (some byte))
          log := .write ptr byte :: w.log}

-- The direct rules for a declaration and a reassignment have the same
-- runtime update. Lexical scope and path clauses are checked separately.
inductive Apply (t : Tool) : Env → Store → Action → Env → Store → Prop where
  | bind {env w m x e n u} (val : Read t env w e n u) :
      Apply t env w (.bind m x e) (update env x n) u
  | set {env w x old cs e n u} (val : Read t env w e n u) :
      Apply t env w (.set x old cs e) (update env x n) u
  | store {env w p e q u n v buf}
      (ptr : Read t env w p q u) (val : Read t env u e n v)
      (out : v.output = some buf) (base : 1024+v.input.size ≤ q)
      (room : q-(1024+v.input.size) < buf.size) (byte : n < 256) :
      Apply t env w (.store p e) env (stored v buf q n)

inductive Sequence (t : Tool) : Env → Store → List Action → Env → Store → Prop where
  | nil {e w} : Sequence t e w [] e w
  | cons {e w a f u as g v}
      (head : Apply t e w a f u) (tail : Sequence t f u as g v) :
      Sequence t e w (a::as) g v

theorem slot_injective {x y : Key} (h : x.slot = y.slot) : x = y := by
  have inv (k : Key) : Key.ofNat k.ctorIdx = k := by cases k <;> rfl
  exact (inv x).symm.trans ((congrArg Key.ofNat (Nat.mul_right_cancel (by decide : 0 < 2) h)).trans
    (inv y))

theorem updated {env r x s n} (init : named env r)
    (bound : s (Key.slot x) = some n) (others : Unchanged 0 x.slot r s) :
    named (update env x n) s := by
  intro y
  by_cases eq : y = x
  · subst y; simp [update,bound]
  have ne : y.slot ≠ x.slot := fun h => eq (slot_injective h)
  rw [others _ (.inl (by unfold Key.slot; omega)) ne,init]
  simp [update,eq]

theorem assigns {x e} (h : compound e) : assign x e = e.events 0 x.slot := by
  cases e <;> first | rfl | contradiction

theorem destination {x e} (h : compound e) : after e x = x := by
  cases e <;> first | rfl | contradiction

theorem run_assign {t env w e n u r} (x : Key)
    (init : named env r) (ok : Read t env w e n u) :
    ∃ s, eval t ⟨.live 0,r,w⟩ (assign x e) = ⟨.live 0,s,u⟩ ∧ named (update env x n) s := by
  by_cases root : compound e
  · obtain ⟨s,go,v,h⟩ := run_root ok r 0 x.slot init
    rw [destination root] at v
    rw [assigns root]
    exact ⟨s,go,updated init v h⟩
  cases e <;> try exact False.elim (root trivial)
  cases ok
  rename_i y cs read
  have v := (init y).trans read
  refine ⟨put r x.slot n,?_,updated init (by simp [put]) (protect (fun _ _ => rfl) _ _)⟩
  simp [eval,assign,perform,act,evaluate,v]

theorem read_assign {t env w e r x s u} (init : named env r)
    (done : eval t ⟨.live 0,r,w⟩ (assign x e) = ⟨.live 0,s,u⟩) :
    ∃ n, Read t env w e n u ∧ named (update env x n) s := by
  by_cases root : compound e
  · rw [assigns root] at done
    obtain ⟨frame,read⟩ := read_root init done
    obtain ⟨n,eq⟩ := read.2 root
    refine ⟨n,read.1 n eq,updated init ?_ frame⟩
    rw [destination root] at eq
    exact eq
  cases e <;> try exact False.elim (root trivial)
  rename_i y cs
  cases read : r y.slot <;> simp [eval,assign,perform,act,evaluate,read,fault] at done
  obtain ⟨rfl,rfl⟩ := done
  exact ⟨_,.var ((init y).symm.trans read),
    updated init (by simp [put]) (protect (fun _ _ => rfl) _ _)⟩

theorem run_action {t env w a f u r} (init : named env r) (ok : Apply t env w a f u) :
    ∃ s, eval t ⟨.live 0,r,w⟩ a.events = ⟨.live 0,s,u⟩ ∧ named f s := by
  cases ok with
  | bind val | set val => exact run_assign _ init val
  | @store p e q v n y buf ptr val out base room byte =>
    obtain ⟨s,e0,e1,e2⟩ := run_expr ptr r 0 init
    obtain ⟨j,d0,d1,d2⟩ := run_expr val s 1 (stable_name e2 init)
    have jq : j (p.place 0) = some q := (d2 _ (place_ok p 0)).trans e1
    refine ⟨j,?_,stable_name d2 (stable_name e2 init)⟩
    unfold eval at e0 d0 ⊢
    simp only [Action.events,List.foldl_append,e0,d0,List.foldl_cons,List.foldl_nil]
    simp [perform,act,jq,d1,out,base,room,byte,Store.base,stored]

theorem store {t r w i j s u}
    (h : eval t ⟨.live 0,r,w⟩ [.store i j] = ⟨.live 0,s,u⟩) :
    ∃ q n buf, r i = some q ∧ r j = some n ∧ w.output = some buf ∧
      1024+w.input.size ≤ q ∧ q-(1024+w.input.size) < buf.size ∧ n < 256 ∧
      s = r ∧ u = stored w buf q n := by
  cases a : r i <;> cases b : r j <;> cases c : w.output <;>
    simp [eval,perform,act,a,b,c,fault,Store.base] at h
  split at h
  · rename_i bounds
    simp only [State.mk.injEq,true_and] at h
    exact ⟨_,_,_,rfl,rfl,rfl,bounds.1,bounds.2.1,bounds.2.2,h.1.symm,h.2.symm⟩
  simp at h

theorem read_action {t env w a r s u} (init : named env r)
    (done : eval t ⟨.live 0,r,w⟩ (Action.events a) = ⟨.live 0,s,u⟩) :
    ∃ f, Apply t env w a f u ∧ named f s := by
  cases a with
  | bind m x e =>
    obtain ⟨_,val,h⟩ := read_assign (x := x) (e := e) init done
    exact ⟨_,.bind val,h⟩
  | set x old cs e =>
    obtain ⟨_,val,h⟩ := read_assign (x := x) (e := e) init done
    exact ⟨_,.set val,h⟩
  | store p e =>
    rw [Action.events,List.append_assoc] at done
    obtain ⟨k,y,first,tail⟩ := intermediate done
    obtain ⟨j,z,second,last⟩ := intermediate tail
    obtain ⟨q,n,buf,jq,jn,out,base,room,byte,rfl,rfl⟩ := store last
    obtain ⟨h0,p0⟩ := read_expr init first
    obtain ⟨h1,p1⟩ := read_expr (stable_name h0 init) second
    have kq := (h1 _ (place_ok p 0)).symm.trans jq
    exact ⟨_,.store (p0.1 q kq) (p1.1 n jn) out base room byte,
      stable_name h1 (stable_name h0 init)⟩

theorem run_sequence {t env w steps f u r} (init : named env r)
    (ok : Sequence t env w steps f u) :
    ∃ s, eval t ⟨.live 0,r,w⟩ (steps.flatMap Action.events) = ⟨.live 0,s,u⟩ ∧ named f s := by
  induction ok generalizing r with
  | nil => exact ⟨r,rfl,init⟩
  | cons head tail ih =>
    obtain ⟨k,e₁,h₁⟩ := run_action init head
    obtain ⟨s,e₂,h₂⟩ := ih h₁
    refine ⟨s,?_,h₂⟩
    unfold eval at e₁ e₂ ⊢
    rw [List.flatMap_cons,List.foldl_append,e₁,e₂]

theorem read_sequence {t env w steps r s u} (init : named env r)
    (done : eval t ⟨.live 0,r,w⟩ (List.flatMap Action.events steps) = ⟨.live 0,s,u⟩) :
    ∃ f, Sequence t env w steps f u ∧ named f s := by
  induction steps generalizing env w r with
  | nil => cases done; exact ⟨_,.nil,init⟩
  | cons x xs ih =>
    rw [List.flatMap_cons] at done
    obtain ⟨k,v,first,rest⟩ := intermediate done
    obtain ⟨e,head,h⟩ := read_action init first
    obtain ⟨f,tail,last⟩ := ih h rest
    exact ⟨f,.cons head tail,last⟩

theorem sequence_iff {t env w steps f u r} (init : named env r) :
    Sequence t env w steps f u ↔
      ∃ s, eval t ⟨.live 0,r,w⟩ (steps.flatMap Action.events) = ⟨.live 0,s,u⟩ ∧ named f s := by
  refine ⟨run_sequence init,?_⟩
  rintro ⟨s,done,h⟩
  obtain ⟨e,seq,last⟩ := read_sequence init done
  have eq : e = f := funext fun x => (last x).symm.trans (h x)
  exact eq ▸ seq

theorem expression_iff {t env w e n u r} (d : Nat) (init : named env r) :
    Read t env w e n u ↔
      ∃ s, eval t ⟨.live 0,r,w⟩ (value d e) = ⟨.live 0,s,u⟩ ∧ s (e.place d) = some n := by
  constructor
  · intro h
    obtain ⟨s,eq,get,_⟩ := run_expr h r d init
    exact ⟨s,eq,get⟩
  rintro ⟨s,eq,get⟩
  exact (read_expr init eq).2.1 n get

end Codec.Typed.Direct
