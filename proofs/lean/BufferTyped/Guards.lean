import BufferTyped.Programs

/- Sidecars are generated from lexical paths in Body.words. The tracker
   uses the same path extension at runtime. It is separate from execution
   and has no authority to bypass a test or alter a variable. -/
namespace BufferTyped
open BufferCore

def trueBound (v : Env) (clause : Nat × Nat × Word) : Prop :=
  let x := (v clause.1).toInt
  let n := clause.2.2.toInt
  match clause.2.1 with
  | 4 => x < n
  | 16 => x ≥ n
  | 17 => x ≤ n
  | 18 => x > n
  | _ => False

def Holds (v : Env) (fs : Facts) := ∀ z ∈ fs, trueBound v z

def literalTest : Expr → Bool
  | .bin o (.var _) (.lit _) => !o.arith
  | _ => false

theorem refine_more (fs : Facts) (t : Bool) (e : Expr) : fs ⊆ refinePath fs t e := by
  unfold refinePath
  split
  · exact List.subset_append_left ..
  · exact List.Subset.refl _

theorem guard_truth {v fs e} (holds : Holds v fs) (test : literalTest e = true) :
    Holds v (refinePath fs (decide (e.eval v ≠ 0)) e) := by
  unfold literalTest at test
  split at test
  · rename_i o x n
    intro z mem
    rcases List.mem_append.mp mem with old|new
    · exact holds z old
    · rw [List.mem_singleton.mp new]
      cases o <;> simp [Bin.arith] at test
      all_goals
        simp [Expr.eval,Bin.eval,BitVec.slt_iff_toInt_lt,trueBound,Bin.tag]
        split <;> grind
  · contradiction

def Action.touches (x : Nat) : Action → Bool
  | .write _ y _ | .alloc y _ | .load y _ => y == x
  | .store .. => false

def clean (f : Facts) (a : List Action) := a.all fun op => f.all (fun z => !op.touches z.1)

def safe (fs : Facts) : Body → Bool
  | .stop a | .ret a _ => clean fs a
  | .loop a _ b k => clean fs a && safe fs b && safe fs k
  | .branch a e y n k =>
    clean fs a && literalTest e && safe (refinePath fs true e) y &&
      safe (refinePath fs false e) n && safe fs k

theorem safe_source (t : Tool) : safe [] (source t) = true := by cases t <;> decide +kernel

theorem unaffected {x op} (no : Action.touches x op = false) (u : Machine) :
    (perform u op).locals x = u.locals x := by
  cases op <;> simp [Action.touches] at no
  all_goals
    simp only [perform]
    repeat' split
    all_goals first | rfl | simp [set,Ne.symm no]

theorem clean_actions {f a} (good : clean f a = true) (u : Machine) (ok : Holds u.locals f) :
    Holds (a.foldl perform u).locals f := by
  induction a generalizing u with
  | nil => exact ok
  | cons first rest ih =>
    simp only [clean,List.all_cons,Bool.and_eq_true] at good
    apply ih good.2
    intro z mem
    have no := List.all_eq_true.mp good.1 z mem
    simp only [Bool.not_eq_true'] at no
    unfold trueBound
    rw [unaffected no]
    exact ok z mem

abbrev Trail := List Facts

def top : Trail → Facts
  | [] => []
  | f::_ => f

inductive Context : Cursor → Trail → Facts → Prop where
  | empty (f) : Context [] [] f
  | code {c d f g b} (sub : f ⊆ g) (checked : safe f b = true) (rest : Context c d f) :
      Context (.code b :: c) (f :: d) g
  | test {c d f g e b k} (sub : f ⊆ g) (body : safe f b = true) (next : safe f k = true)
      (rest : Context c d f) : Context (.header e b k :: c) (f :: d) g

theorem widen {c d f g} (ctx : Context c d f) (sub : f ⊆ g) : Context c d g := by
  cases ctx with
  | empty => exact .empty _
  | code h v t => exact .code (h.trans sub) v t
  | test h a b t => exact .test (h.trans sub) a b t

def markRest (k : Body) (f : Facts) (d : Trail) : Trail :=
  match k with | .stop [] => d | _ => f :: d

theorem resume_context {c d f k} (ctx : Context c d f) (good : safe f k = true) :
    Context (resume k c) (markRest k f d) f := by
  cases k with
  | stop a =>
    cases a with
    | nil => exact ctx
    | cons => exact .code (List.Subset.refl _) good ctx
  | _ => exact .code (List.Subset.refl _) good ctx

def tracks (u : Machine) (d : Trail) :=
  ∀ c, u.status = .live c → Context c d (top d) ∧ Holds u.locals (top d)

theorem pop_context {c d f v w} (ctx : Context c d f) (ok : Holds v f) :
    tracks ⟨.live c,v,w⟩ d := by
  intro c' h
  cases Status.live.inj h
  cases ctx with
  | empty => exact ⟨.empty _,by simp [top,Holds]⟩
  | code h good t => exact ⟨.code (List.Subset.refl _) good t,fun z m => ok z (h m)⟩
  | test h a b t => exact ⟨.test (List.Subset.refl _) a b t,fun z m => ok z (h m)⟩

theorem current_clean {c d g} (ctx : Context c d g) :
    clean (top d) (pending c).1 = true := by
  cases ctx with
  | @code _ _ _ _ b _ good _ =>
    cases b <;> simp [safe,pending,top] at good ⊢ <;> grind
  | _ => rfl

theorem current_truth {u d} (ok : tracks u d) {c} (live : u.status = .live c) (n : Nat) :
    Holds (partialTick u n).locals (top d) := by
  obtain ⟨ctx,holds⟩ := ok c live
  have h := current_clean ctx
  have sub : clean (top d) ((pending c).1.take n) = true := by
    apply List.all_eq_true.mpr
    exact fun z mem => List.all_eq_true.mp h z (List.mem_of_mem_take mem)
  simpa only [partialTick,live] using clean_actions sub u holds

end BufferTyped
