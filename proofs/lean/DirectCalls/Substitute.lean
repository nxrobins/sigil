import CodecWasm.Evidence

namespace DirectCalls.Replacement
open CodecWasm
open Codec (Tool Byte)
open Codec.Air (domain summary)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

-- Count one ordinary instruction, or a call followed by all helper reductions.
def width (f : Body) (s : VM) : Nat :=
  match step f s with
  | .called _ q .. => 1 + ((complete 144 q).map Prod.fst).getD 0
  | _ => 1

def outside : VM → Prop
  | .called .. => False
  | _ => True

def switched (f g : Body) (w : Store) (u v : VM) : Prop :=
  (outside u ∧ u = v) ∨ ∃ a pc r stack,
    u = .called a (enter f a) pc r stack w ∧
    v = .called a (enter g a) pc r stack w

theorem op_change (f g i p r stack w) :
    switched f g w (action f i p r stack w) (action g i p r stack w) := by
  unfold action
  split <;> try exact .inr ⟨_,_,_,_,rfl,rfl⟩
  all_goals
    left
    refine ⟨?_,rfl⟩
    try unfold branch
    repeat' first | exact True.intro | split

theorem step_change (f g s) (ext : outside s) :
    switched f g s.store (step f s) (step g s) := by
  cases s with
  | halt => exact .inl ⟨trivial,rfl⟩
  | called => contradiction
  | live pc r st w =>
    rcases pc with ⟨c,ls⟩
    simp only [step,VM.store]
    split <;> first | exact .inl ⟨trivial,rfl⟩ | apply op_change

def agrees (t : Tool) (f : Body) :=
  ∀ a : Word, a.toNat < domain t → ∃ k y,
    complete 144 (enter f a) = some (k,y) ∧ k ≤ 144 ∧ y.toNat = summary t a.toNat

theorem original (t : Tool) : agrees t (callee t) := by
  intro a h
  have e : word a.toNat = a := by rw [word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨k,y,done,le,res⟩ := returns h
  rw [e] at done
  exact ⟨k,y,done,le,res⟩

theorem alternative {t u : Tool} (same : t.encoder = u.encoder) : agrees t (callee u) := by
  unfold agrees domain summary
  rw [same]
  exact original u

def status : VM → Option Result
  | .halt z _ => some z
  | _ => none

def silent (f : Body) (s : VM) :=
  0 < width f s ∧ width f s ≤ 145 ∧ outside (walk f (width f s) s) ∧
    ∀ i < width f s, (walk f i s).store = s.store ∧ status (walk f i s) = status s

theorem ordinary {f s} (ext : outside (step f s)) :
    silent f s ∧ walk f (width f s) s = step f s := by
  have h : width f s = 1 := by
    unfold width
    cases h : step f s <;> try rfl
    rw [h] at ext
    contradiction
  rw [silent,h]
  refine ⟨⟨by decide,by decide,ext,?_⟩,rfl⟩
  intro i lt
  rw [show i = 0 by omega,walk]
  exact ⟨rfl,rfl⟩

theorem helper {f s a pc r st k y}
    (call : step f s = .called a (enter f a) pc r st s.store)
    (done : complete 144 (enter f a) = some (k,y)) (le : k ≤ 144) :
    silent f s ∧ walk f (width f s) s =
      .live pc r (.i64 y :: st) {s.store with log := .call a.toNat y.toNat :: s.store.log} := by
  have live : status s = none := by
    cases s <;> try rfl
    contradiction
  have eq : width f s = 1 + k := by simp [width,call,done]
  have result : walk f (width f s) s =
      .live pc r (.i64 y :: st) {s.store with log := .call a.toNat y.toNat :: s.store.log} := by
    rw [eq,Nat.add_comm,walk,call,exitFrame done]
  refine ⟨⟨by omega,by omega,by rw [result]; trivial,?_⟩,result⟩
  intro i hi
  cases i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i =>
    obtain ⟨q,e,_⟩ := helper_prefix (f := f) a pc r st s.store done i (by omega)
    rw [walk,call,e,live]
    exact ⟨rfl,rfl⟩

structure Together (f g : Body) (s : VM) : Prop where
  first : silent f s
  second : silent g s
  meet : walk f (width f s) s = walk g (width g s) s

theorem coupled {t : Tool} {xs : Array Byte} {g s} (hx : xs.size ≤ t.limit)
    (good : agrees t g) {b n} (seen : trace t xs b n = s) (ext : outside s) :
    Together (callee t) g s := by
  rcases step_change (callee t) g s ext with ⟨ordinary1,eq⟩|⟨a,pc,r,st,h,j⟩
  · obtain ⟨left,le⟩ := ordinary ordinary1
    obtain ⟨right,re⟩ := ordinary (show outside (step g s) by rw [←eq]; exact ordinary1)
    exact ⟨left,right,by rw [le,re,eq]⟩
  · have ok : a.toNat < domain t := by
      have reached : trace t xs b (n+1) =
          .called a (enter (callee t) a) pc r st s.store := by
        unfold trace at *
        rw [compose,seen]
        exact h
      exact (frame_safe hx reached).1
    obtain ⟨k,y,d,ik,vy⟩ := original t a ok
    obtain ⟨m,z,e,im,vz⟩ := good a ok
    have same : y = z := BitVec.eq_of_toNat_eq (vy.trans vz.symm)
    obtain ⟨left,le⟩ := helper h d ik
    obtain ⟨right,re⟩ := helper j e im
    exact ⟨left,right,by rw [le,re,same]⟩

def clock (f : Body) (s : VM) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let n := clock f s k
    n + width f (walk f n s)

def cut (f : Body) (s : VM) (k : Nat) := walk f (clock f s k) s

theorem at_cut {t : Tool} {xs : Array Byte} {g} (hx : xs.size ≤ t.limit)
    (good : agrees t g) (b k : Nat) :
    let s := machine t xs b
    cut (callee t) s k = cut g s k ∧ Together (callee t) g (cut (callee t) s k) := by
  dsimp only
  induction k with
  | zero => exact ⟨rfl,coupled hx good (b := b) (n := 0) rfl trivial⟩
  | succ k ih =>
    let s := machine t xs b
    let f := callee t
    have a (v) : cut v s (k+1) = walk v (width v (cut v s k)) (cut v s k) := by
      rw [cut,clock,compose]
      rfl
    refine ⟨?_,coupled hx good (b := b) (n := clock f s (k+1)) rfl ?_⟩
    · rw [a f,a g,←ih.1]
      exact ih.2.meet
    rw [a f]
    exact ih.2.first.2.2.1

-- The clocks skip over complete helper calls. A partial call maps to its
-- issuing instruction, before the return event is appended to the log.
def steady (f s) := ∀ k, silent f (cut f s k)

theorem limits {f s} (h : steady f s) (k : Nat) :
    clock f s k < clock f s (k+1) ∧ clock f s (k+1) ≤ clock f s k + 145 := by
  have a := (h k).1
  have b := (h k).2.1
  change _ < clock f s k + width f (cut f s k) ∧
    clock f s k + width f (cut f s k) ≤ clock f s k + 145
  omega

theorem increasing {f s} (h : steady f s) {i j : Nat} (le : i ≤ j) :
    clock f s i ≤ clock f s j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (limits h _).1)

theorem bounds {f s} (h : steady f s) (k : Nat) :
    k ≤ clock f s k ∧ clock f s k ≤ 145 * k := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    have a := limits h k
    omega

def slot (f : Body) (s : VM) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := slot f s n
    if clock f s (k+1) ≤ n+1 then k+1 else k

theorem bracket {f s} (h : steady f s) (n : Nat) :
    clock f s (slot f s n) ≤ n ∧ n < clock f s (slot f s n + 1) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,(limits h 0).1⟩
  | succ n ih =>
    have larger := limits h (slot f s n+1)
    rw [slot]
    split <;> omega

theorem slot_order (f s) {i j : Nat} (le : i ≤ j) :
    slot f s i ≤ slot f s j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [slot]
    split <;> omega

def view (v : VM) := (v.store,status v)

theorem same_view {f s} (h : steady f s) (n : Nat) :
    view (walk f n s) = view (cut f s (slot f s n)) := by
  let k := slot f s n
  obtain ⟨le,lt⟩ := bracket h n
  change clock f s k ≤ n at le
  change n < clock f s k + width f (cut f s k) at lt
  have hi : n - clock f s k < width f (cut f s k) := by omega
  obtain ⟨world,state⟩ := (h k).2.2.2 _ hi
  have same : walk f (n-clock f s k) (cut f s k) = walk f n s := by
    rw [cut,←compose,Nat.add_sub_of_le le]
  rw [same] at world state
  exact Prod.ext world state

def align (f g s n) := clock g s (slot f s n)

structure Timed (f g : Body) (s : VM) : Prop where
  start : align f g s 0 = 0
  ordered : ∀ i j, i ≤ j → align f g s i ≤ align f g s j
  cost : ∀ n, align f g s n ≤ 145 * n
  each : ∀ n, view (walk f n s) = view (walk g (align f g s n) s)
  full : ∀ k, walk f (clock f s k) s = walk g (clock g s k) s

theorem timed {f g s} (hf : steady f s) (hg : steady g s)
    (meet : ∀ k, cut f s k = cut g s k) : Timed f g s := by
  refine ⟨rfl,fun _ _ le => increasing hg (slot_order f s le),?_,?_,meet⟩
  · intro n
    have hi := (bounds hg (slot f s n)).2
    have small := (bounds hf (slot f s n)).1
    have early := (bracket hf n).1
    unfold align
    omega
  intro n
  rw [same_view hf,meet]
  rfl

theorem substitution {t : Tool} {xs : Array Byte} {g} (hx : xs.size ≤ t.limit)
    (good : agrees t g) (b : Nat) :
    Timed (callee t) g (machine t xs b) ∧ Timed g (callee t) (machine t xs b) := by
  have both := at_cut hx good b
  have h : steady (callee t) (machine t xs b) := fun k => (both k).2.first
  have j : steady g (machine t xs b) := by
    intro k
    rw [←(both k).1]
    exact (both k).2.second
  exact ⟨timed h j (fun k => (both k).1),timed j h (fun k => (both k).1.symm)⟩

theorem terminal {s u : VM} (h : view s = view u) {z w}
    (done : s = .halt z w) : u = .halt z w := by
  subst s
  cases u <;> simp [view,status,VM.store] at *
  exact ⟨h.2.symm,h.1.symm⟩

-- This is a modeled substitution, with the fixed caller's entry state.
-- Authorizing or launching a changed image requires separate evidence.
structure ResultOf (t : Tool) (xs : Array Byte) (b : Nat) (g : Body) : Prop where
  clocks : Timed (callee t) g (machine t xs b) ∧ Timed g (callee t) (machine t xs b)
  frames : ∀ n, Protected t xs b (walk g n (machine t xs b)).store
  clean : ∀ n w, walk g n (machine t xs b) ≠ .halt .trap w ∧
    ∀ j, walk g n (machine t xs b) ≠ .halt (.forbidden j) w
  result : ∀ n z w, walk g n (machine t xs b) = .halt z w → Contract t xs b z w
  finishes : ∀ n, 145 * bound t xs ≤ n →
    walk g n (machine t xs b) = .halt (finalResult t xs b) (lastStore t xs b)
  visible : ∀ ys, (∃ n, observe (walk g n (machine t xs b)) = some ys) ↔
    (Codec.Typed.schedule t xs).fee ≤ b ∧ ys = t.compute xs.toList

theorem preserves {t : Tool} {xs : Array Byte} {g} (hx : xs.size ≤ t.limit)
    (good : agrees t g) (b : Nat) : ResultOf t xs b g := by
  have both := substitution hx good b
  let s := machine t xs b
  have convert {n z w} (h : walk g n s = .halt z w) :
      trace t xs b (align g (callee t) s n) = .halt z w :=
    terminal (both.2.each n) h
  have endRun := terminal (both.1.each _) (finite hx b (bound t xs) (Nat.le_refl _))
  refine ⟨both,?_,?_,?_,?_,?_⟩
  · intro n
    have same := congrArg Prod.fst (both.2.each n)
    change (walk g n s).store = (trace t xs b (align g (callee t) s n)).store at same
    rw [same]
    exact secure hx _ _
  · intro n w
    have avoid := no_trap hx b (align g (callee t) s n) w
    exact ⟨fun e => avoid.1 (convert e),fun j e => avoid.2 j (convert e)⟩
  · exact fun _ _ _ e => outcome hx (convert e)
  · intro n large
    have le := Nat.le_trans (both.1.cost (bound t xs)) large
    rw [←Nat.add_sub_of_le le,compose,endRun,halted]
  intro ys
  rw [←CodecWasm.visible hx b ys]
  have seen {u v} (h : view u = view v) : observe u = observe v := by
    cases u <;> cases v <;> try rfl
    all_goals simp only [view,Prod.mk.injEq,status,VM.store,reduceCtorEq,
      and_false,Option.some.injEq] at h
    all_goals first | contradiction | rw [h.1,h.2]
  exact ⟨fun ⟨n,h⟩ => ⟨_,(seen (both.2.each n)).symm.trans h⟩,
    fun ⟨n,h⟩ => ⟨_,(seen (both.1.each n)).symm.trans h⟩⟩

theorem exchange {t u : Tool} (same : t.encoder = u.encoder)
    {xs : Array Byte} (hx : xs.size ≤ t.limit) (b : Nat) :
    ResultOf t xs b (callee u) := preserves hx (alternative same) b

end DirectCalls.Replacement
