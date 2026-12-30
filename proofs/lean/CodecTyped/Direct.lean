import CodecTyped.Machine
namespace Codec.Typed.Direct
open Air
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Env := Key → Option Nat

-- Big-step successful evaluation over lexical names. No temp or variable
-- layout enters this judgment. Expressions can change memory and credit,
-- never the lexical environment.
inductive Read (t : Tool) (env : Env) : Store → Expr → Nat → Store → Prop where
  | num {w n} (small : n < 2^63) : Read t env w (.num n) n w
  | var {w x cs n} (h : env x = some n) : Read t env w (.get x cs) n w
  | bin {w u v a b x y z op}
      (left : Read t env w a x u) (right : Read t env u b y v)
      (computed : compute op x y = some z) : Read t env w (.bin op a b) z v
  | load {w u a ptr value}
      (e : Read t env w a ptr u) (off : ptr ≥ 1024) (ok : u.input[ptr-1024]? = some value) :
      Read t env w (.load a) value.val {u with log := .read ptr value :: u.log}
  | alloc {w u a n} (e : Read t env w a n u) (empty : u.output = none)
      (room : 1024+u.input.size+n ≤ 65536) :
      Read t env w (.alloc a) (1024+u.input.size)
        {u with output := some (Array.replicate n none)
                log := .alloc (1024+u.input.size) n :: u.log}
  | call {w u a v} (e : Read t env w a v u)
      (budget : u.credit > 0) (ok : v < domain t) :
      Read t env w (.call a) (summary t v)
        {u with credit := u.credit - 1
                log := .call v (summary t v) :: .debit :: u.log}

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

theorem protect {d a b} (h : Stable (d+1) a b) (dst n : Nat) :
    Unchanged d dst a (put b dst n) := by
  intro k hk ne
  simp [put,ne,h _ (before hk)]

theorem preserve {a b c d} (h : Stable (d+1) a b) (k : Stable (d+2) b c) :
    Stable (d+1) a c := by
  intro i hi
  exact (k i (before hi)).trans (h i hi)

theorem run_root {t env w e n u} (h : Read t env w e n u) (r d dst)
    (init : named env r) :
    ∃ s, eval t ⟨.live 0,r,w⟩ (e.events d dst) = ⟨.live 0,s,u⟩ ∧
      s (after e dst) = some n ∧ Unchanged d dst r s := by
  induction h generalizing r d dst with
  | @num w n small =>
    refine ⟨put r dst n,?_,?_,?_⟩
    · simp [eval,Expr.events,perform,act,evaluate,small]
    · simp [after,put]
    exact protect (fun _ _ => rfl) _ _
  | var h => exact ⟨r,rfl,(init _).trans h,fun _ _ _ => rfl⟩
  | @bin w u v a b x y z op l r' computed left right =>
    obtain ⟨s,x0,x1,x2⟩ := left r (d+1) (temp (d+1)) init
    rw [location] at x1
    have xs := stack x2
    obtain ⟨p,y0,y1,y2⟩ := right s (d+2) (temp (d+2)) (stable_name xs init)
    rw [location] at y1
    have xp : p (a.place (d+1)) = some x := (stack y2 _ (place_ok a _)).trans x1
    refine ⟨put p dst z,?_,by simp [after,put],protect (preserve xs (stack y2)) _ _⟩
    unfold eval at x0 y0 ⊢
    simp only [Expr.events,List.foldl_append,x0,y0,List.foldl_cons,List.foldl_nil]
    simp [perform,act,evaluate,xp,y1,computed]
  | @load w u a p v l off ok e =>
    obtain ⟨q,e0,e1,e2⟩ := e r (d+1) (temp (d+1)) init
    rw [location] at e1
    refine ⟨put q dst v.val,?_,by simp [after,put],protect (stack e2) _ _⟩
    unfold eval at e0 ⊢
    simp only [Expr.events,List.foldl_append,e0,List.foldl_cons,List.foldl_nil]
    simp [perform,act,e1,off,ok]
  | @alloc w u a n l empty room e =>
    obtain ⟨q,e0,e1,e2⟩ := e r (d+1) (temp (d+1)) init
    rw [location] at e1
    refine ⟨put q dst (1024+u.input.size),?_,by simp [after,put],protect (stack e2) _ _⟩
    unfold eval at e0 ⊢
    simp only [Expr.events,List.foldl_append,e0,List.foldl_cons,List.foldl_nil]
    simp [perform,act,Store.base,e1,empty,room]
  | @call w u a v l budget ok e =>
    obtain ⟨q,e0,e1,e2⟩ := e r (d+1) (temp (d+1)) init
    rw [location] at e1
    refine ⟨put q dst (summary t v),?_,by simp [after,put],protect (stack e2) _ _⟩
    have invoke : target t v = some (summary t v) := by
      rw [same_helper,agree]
      simp [spec,checkedCall,ok]
    unfold eval at e0 ⊢
    simp only [Expr.events,List.foldl_append,e0,List.foldl_cons,List.foldl_nil]
    simp [perform,act,charge,e1,Nat.ne_of_gt budget,invoke]

theorem run_expr {t env w e n u} (h : Read t env w e n u) (r d)
    (init : named env r) :
    ∃ s, eval t ⟨.live 0,r,w⟩ (value d e) = ⟨.live 0,s,u⟩ ∧
      s (e.place d) = some n ∧ Stable d r s := by
  obtain ⟨s,eq,get,stable⟩ := run_root h r d (temp d) init
  rw [location] at get
  exact ⟨s,eq,get,stack stable⟩

end Codec.Typed.Direct
