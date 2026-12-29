import RuntimeImports.Encoded

namespace RuntimeImports.WitnessCheck
open SolverHost SolverHost.CNF

theorem joined {db middle out left right} (l : derive db left = some middle)
    (r : derive middle right = some out) : derive db (left ++ right) = some out := by
  induction left generalizing db with
  | nil => simp [derive] at l; subst middle; exact r
  | cons s rest ih =>
    rw [derive] at l
    rw [List.cons_append,derive]
    split at l
    · contradiction
    next => exact ih l

theorem pair {db : Formula} {a : Atom} {c d : Clause}
    (mc : c ∈ db) (md : d ∈ db) (pos : ⟨a,true⟩ ∈ c) (neg : ⟨a,false⟩ ∈ d) :
    ∃ step, derive db [step] = some (resolve a c d :: db) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mc
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp md
  exact ⟨⟨i,j,a⟩, by simp [derive,applyStep,hi,hj,pos,neg]⟩

def setting (ρ : Env) (a : Atom) (b : Bool) : Env :=
  fun v => if v = a then b else ρ v

def Bad (q : Formula) (xs : List Atom) (ρ : Env) (c : Clause) :=
  ∀ l ∈ c, l.atom ∈ variables q ∧ l.atom ∉ xs ∧ ρ l.atom ≠ l.positive

theorem other {q xs ρ c a b} (bad : Bad q xs (setting ρ a b) c)
    {l : Literal} (mem : l ∈ c) (diff : l ≠ ⟨a,!b⟩) :
    l.atom ∈ variables q ∧ l.atom ∉ a::xs ∧ ρ l.atom ≠ l.positive := by
  obtain ⟨domain,free,no⟩ := bad l mem
  have distinct : l.atom ≠ a := by
    intro same
    cases l with
    | mk v sign =>
      change v = a at same
      subst v
      cases b <;> cases sign <;> simp_all [setting]
  exact ⟨domain, by simp [distinct,free], by simpa [setting,distinct] using no⟩

theorem branch {q xs ρ c a b} (bad : Bad q xs (setting ρ a b) c)
    (absent : Literal.mk a (!b) ∉ c) : Bad q (a::xs) ρ c :=
  fun _ mem => other bad mem (by rintro rfl; contradiction)

theorem merged {q xs ρ c d a} (lc : Bad q xs (setting ρ a false) c)
    (rd : Bad q xs (setting ρ a true) d) : Bad q (a::xs) ρ (resolve a c d) := by
  intro l mem
  rcases List.mem_append.mp (List.mem_eraseDups.mp mem) with left|right
  · obtain ⟨h,e⟩ := List.mem_filter.mp left
    exact other lc h (of_decide_eq_true e)
  · obtain ⟨h,e⟩ := List.mem_filter.mp right
    exact other rd h (of_decide_eq_true e)

theorem conflict {q : Formula} (h : ¬ Satisfiable q) (xs : List Atom) (ρ : Env)
    {db : Formula} (origin : q ⊆ db) :
    ∃ p out c, derive db p = some out ∧ db ⊆ out ∧ c ∈ out ∧ Bad q xs ρ c := by
  induction xs generalizing ρ db with
  | nil =>
    have no : ¬ Models ρ q := fun ok => h ⟨ρ,ok⟩
    have existsBad : ∃ c ∈ q, ¬ Holds ρ c := by
      apply Classical.byContradiction
      intro all
      exact no (fun c m => Classical.byContradiction (fun bad => all ⟨c,m,bad⟩))
    obtain ⟨c,mem,fail⟩ := existsBad
    exact ⟨[],db,c,rfl,List.Subset.refl _,origin mem,
      fun l m => ⟨declared mem m,by simp,fun good => fail ⟨l,m,good⟩⟩⟩
  | cons a xs ih =>
    obtain ⟨l,x,c,lo,keep,left,lc⟩ := ih (setting ρ a false) origin
    by_cases pos : Literal.mk a true ∈ c
    · obtain ⟨r,y,d,ro,more,right,rd⟩ := ih (setting ρ a true) (origin.trans keep)
      by_cases neg : Literal.mk a false ∈ d
      · obtain ⟨s,last⟩ := pair (more left) right pos neg
        exact ⟨l ++ r ++ [s],_,_,joined (joined lo ro) last,
          fun _ m => List.mem_cons_of_mem _ (more (keep m)),List.mem_cons_self,merged lc rd⟩
      · exact ⟨l ++ r,y,d,joined lo ro,keep.trans more,right,branch rd neg⟩
    · exact ⟨l,x,c,lo,keep,left,branch lc pos⟩

theorem refutation {q : Formula} : (∃ p, refutes q p = true) ↔ ¬ Satisfiable q := by
  constructor
  · rintro ⟨p,h⟩; exact refuted h
  intro h
  obtain ⟨p,out,c,steps,_,mem,bad⟩ := conflict h (variables q) (fun _ => false) (List.Subset.refl q)
  have empty : c = [] := by
    cases c with
    | nil => rfl
    | cons l tail =>
      obtain ⟨inside,outside,_⟩ := bad l List.mem_cons_self
      exact False.elim (outside inside)
  refine ⟨p,?_⟩
  rw [refutes,steps]
  exact List.any_eq_true.mpr ⟨c,mem,by simp [empty]⟩

theorem exact_verdict {q : Formula} {z : Int} :
    (∃ cert, accepts q z cert = true) ↔
    (z = 1 ∧ Satisfiable q) ∨ (z = 0 ∧ ¬ Satisfiable q) := by
  constructor
  · rintro ⟨cert,ok⟩; exact sound ok
  rintro (⟨rfl,h⟩|⟨rfl,h⟩)
  · obtain ⟨trues,ok⟩ := witness.mpr h
    exact ⟨.model trues,by simp [accepts,ok]⟩
  · obtain ⟨proof,ok⟩ := refutation.mpr h
    exact ⟨.contradiction proof,by simp [accepts,ok]⟩

theorem fresh_iff {g q tail n o} (grant : g ≠ 0) (bound : g ≤ 256)
    (size : (wire q).length ≤ cap) (paid : 0 < n) (ne : q ≠ []) (f : Filter) :
    let c := fresh g (wire q) tail
    (∃ cert, certify canonical c n o f (expected c n f (.solve (wire q) o)) q cert = some o.code)
      ↔ (o = .sat ∧ Satisfiable q) ∨ (o = .unsat ∧ ¬ Satisfiable q) := by
  dsimp only
  constructor
  · rintro ⟨cert,h⟩
    rcases (truth h).1 with ⟨_,obs,m⟩|⟨_,obs,m⟩
    · exact .inl ⟨obs,m⟩
    · exact .inr ⟨obs,m⟩
  intro h
  have good : (o.code = 1 ∧ Satisfiable q) ∨ (o.code = 0 ∧ ¬ Satisfiable q) := by
    rcases h with ⟨rfl,m⟩|⟨rfl,m⟩
    · exact .inl ⟨rfl,m⟩
    · exact .inr ⟨rfl,m⟩
  obtain ⟨cert,ok⟩ := exact_verdict.mpr good
  exact ⟨cert,WireCheck.checked grant bound size paid ne ok f⟩

end RuntimeImports.WitnessCheck
