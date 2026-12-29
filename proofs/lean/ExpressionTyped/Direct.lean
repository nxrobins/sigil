import ExpressionTyped.Learn

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Direct

abbrev Env := Key → Option Word

-- Big-step successful evaluation over lexical names. No temp or variable
-- layout enters this judgment. Expressions can change memory and credit,
-- never the lexical environment.
inductive Read (env : Env) : World → Expr → Word → World → Prop where
  | num {w n} : Read env w (.num n) (word n) w
  | var {w x cs n} (h : env x = some n) : Read env w (.get x cs) n w
  | bin {w u v a b x y z op}
      (left : Read env w a x u) (right : Read env u b y v)
      (computed : compute op x y = some z) : Read env w (.bin op a b) z v
  | load {w u a ptr value}
      (e : Read env w a ptr u) (ok : u.heap.read ptr.toNat = some value) :
      Read env w (.load a) (word value.toNat) (u.load ptr.toNat value)
  | alloc {w u a n h} (e : Read env w a n u) (room : u.heap.reserve n.toNat = some h) :
      Read env w (.alloc a) (word u.heap.top) (u.grow n.toNat h)

def named (env : Env) (r : Regs) := ∀ x : Key, r x.slot = env x
def Older (d k : Nat) := k%2 = 0 ∨ k < temp d
def Stable (d : Nat) (a b : Regs) := ∀ k, Older d k → b k = a k

theorem stable_name {env a b d} (h : Stable d a b) (v : named env a) : named env b := by
  intro x
  rw [h _ (.inl (by unfold Key.slot; omega))]
  exact v x

theorem never_temp {d k} (h : Older d k) : k ≠ temp d := by
  unfold Older temp at h
  unfold temp
  omega

theorem before {d k} (h : Older d k) : Older (d+1) k := by
  unfold Older temp at *
  omega

theorem place_ok (e : Expr) (d : Nat) : Older (d+1) (e.place d) := by
  cases e <;> simp [Older,Expr.place,temp,Key.slot]

def after (e : Expr) (dst : Nat) := match e with
  | .get x _ => x.slot
  | _ => dst

theorem location (e : Expr) (d : Nat) : after e (temp d) = e.place d := by
  cases e <;> rfl

def Unchanged (d dst : Nat) (a b : Regs) :=
  ∀ k, Older d k → k ≠ dst → b k = a k

theorem stack {a b d} (h : Unchanged d (temp d) a b) : Stable d a b :=
  fun _ hk => h _ hk (never_temp hk)

theorem protect {d a b} (h : Stable (d+1) a b) (dst : Nat) (n : Word) :
    Unchanged d dst a (put b dst n) := by
  intro k hk ne
  simp [BufferCore.put,ne,h _ (before hk)]

theorem preserve {a b c d} (h : Stable (d+1) a b) (k : Stable (d+2) b c) :
    Stable (d+1) a c := by
  intro i hi
  exact (k i (before hi)).trans (h i hi)

theorem run_root {env w e n u} (h : Read env w e n u) (r d dst)
    (init : named env r) :
    ∃ s, eval ⟨.live 0,r,w⟩ (e.events d dst) = ⟨.live 0,s,u⟩ ∧
      s (after e dst) = some n ∧ Unchanged d dst r s := by
  induction h generalizing r d dst with
  | @num w n =>
    exact ⟨_,rfl,by simp [after,BufferCore.put],protect (fun _ _ => rfl) _ _⟩
  | var h => exact ⟨r,rfl,(init _).trans h,fun _ _ _ => rfl⟩
  | @bin w u v a b x y z op l r' computed left right =>
    obtain ⟨s,x0,x1,x2⟩ := left r (d+1) (temp (d+1)) init
    rw [location] at x1
    have xs := stack x2
    obtain ⟨p,y0,y1,y2⟩ := right s (d+2) (temp (d+2)) (stable_name xs init)
    rw [location] at y1
    have xp : p (a.place (d+1)) = some x := (stack y2 _ (place_ok a _)).trans x1
    refine ⟨put p dst z,?_,by simp [after,BufferCore.put],protect (preserve xs (stack y2)) _ _⟩
    unfold eval at x0 y0 ⊢
    simp only [Expr.events,List.foldl_append,x0,y0,List.foldl_cons,List.foldl_nil]
    simp [binary_step,xp,y1,computed]
  | @load w u a p v l ok e =>
    obtain ⟨q,e0,e1,e2⟩ := e r (d+1) (temp (d+1)) init
    rw [location] at e1
    refine ⟨put q dst (word v.toNat),?_,by simp [after,BufferCore.put],protect (stack e2) _ _⟩
    unfold eval at e0 ⊢
    simp only [Expr.events,List.foldl_append,e0,List.foldl_cons,List.foldl_nil]
    simp [exec,BufferCore.exec,assign,e1,ok]
  | @alloc w u a n h l room e =>
    obtain ⟨q,e0,e1,e2⟩ := e r (d+1) (temp (d+1)) init
    rw [location] at e1
    refine ⟨put q dst (word u.heap.top),?_,by simp [after,BufferCore.put],protect (stack e2) _ _⟩
    unfold eval at e0 ⊢
    simp only [Expr.events,List.foldl_append,e0,List.foldl_cons,List.foldl_nil]
    simp [exec,BufferCore.exec,assign,e1,room]

theorem run_expr {env w e n u} (h : Read env w e n u) (r d)
    (init : named env r) :
    ∃ s, eval ⟨.live 0,r,w⟩ (value d e) = ⟨.live 0,s,u⟩ ∧
      s (e.place d) = some n ∧ Stable d r s := by
  obtain ⟨s,eq,get,stable⟩ := run_root h r d (temp d) init
  rw [location] at get
  exact ⟨s,eq,get,stack stable⟩

end Direct

end ExpressionTyped
