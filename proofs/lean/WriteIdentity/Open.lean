import WriteIdentity.Selection

namespace WriteIdentity
open ReadProvider
open FileWrite (Path)

inductive Mode where
  | create | truncate
  deriving Repr, DecidableEq

structure Handle where
  token : Nat
  path : Path
  parent : Nat
  key : Nat
  mode : Mode
  deriving Repr, DecidableEq

/-- Only a regular file with an existing payload can be truncated.
    A creation reserves a previously unused lifetime, including in
    intervening edits. Neither kind may designate a directory. -/
def kind (f : System) (d : Destination) (m : Mode) : Bool :=
  match m with
  | .create =>
    (f.tree d.slot).isNone && (f.files d.key).isNone &&
      (f.entries ++ f.changes).all fun e => e.target != some d.key
  | .truncate => f.tree d.slot == some d.key && (f.files d.key).isSome

/-- Records describe one fixed root and an exclusive regular file.
    A write grant is tested separately. -/
def protectedSite (f : System) (d : Destination) : Bool :=
  indexed f && apart d.trail f.changes &&
    decide (d.slot ∉ d.trail.used) &&
    f.changes.all (fun e => d.slot != e.slot) &&
    decide (f.names d.key = some d.path ∧ d.key ≠ f.root ∧ f.files d.trail.key = none) &&
    (f.entries ++ f.changes).all (fun e => e.slot.1 != d.key) &&
    d.trail.used.all (fun slot => (f.files slot.1).isNone)

def accepts (f : System) (d : Destination) (h : Handle) : Bool :=
  protectedSite f d && kind f d h.mode &&
    decide (h.path = d.path ∧ h.parent = d.trail.key ∧ h.key = d.key)

structure Held (f : System) (d : Destination) (h : Handle) : Prop where
  index : indexed f = true
  parent : apart d.trail f.changes = true
  final : d.slot ∉ d.trail.used
  stable : ∀ e ∈ f.changes, d.slot ≠ e.slot
  label : f.names d.key = some d.path
  root : d.key ≠ f.root
  directory : f.files d.trail.key = none
  regular : ∀ e ∈ f.entries ++ f.changes, e.slot.1 ≠ d.key
  ancestors : ∀ slot ∈ d.trail.used, (f.files slot.1).isNone = true
  mode : kind f d h.mode = true
  path : h.path = d.path
  parentKey : h.parent = d.trail.key
  key : h.key = d.key

variable {f : System} {d : Destination} {h : Handle} {s wire candidate}

theorem held : accepts f d h = true ↔ Held f d h := by
  simp only [accepts,protectedSite,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨i,p⟩,a⟩,z⟩,n,r,m⟩,file⟩,dirs⟩,state⟩,x,y,k⟩
    exact ⟨i,p,a,z,n,r,m,file,dirs,state,x,y,k⟩
  · intro ok
    exact ⟨⟨⟨⟨⟨⟨⟨⟨ok.index,ok.parent⟩,ok.final⟩,ok.stable⟩,ok.label,ok.root,ok.directory⟩,
      ok.regular⟩,ok.ancestors⟩,ok.mode⟩,ok.path,ok.parentKey,ok.key⟩

def created (f : System) (d : Destination) : Tree := edit (f.atCut f.changes) d.bind

theorem pending (loc : Selected f s wire candidate d) (ok : Held f d h)
    {es} (sub : es <+: f.changes) :
    follow (f.atCut es) f.root d.parent = some d.trail ∧
    f.atCut es d.slot = f.tree d.slot ∧
    (h.mode = .create → f.atCut es d.slot = none ∧ f.files h.key = none ∧
       h.key = candidate ∧ ∀ e ∈ f.entries ++ f.changes, e.target ≠ some h.key) ∧
    (h.mode = .truncate → f.atCut es d.slot = some h.key ∧ ∃ xs, f.files h.key = some xs) := by
  have same : f.atCut es d.slot = f.tree d.slot :=
    untouched f.tree (fun e mem => ok.stable _ (sub.subset mem))
  refine ⟨protected_prefix loc.trail ok.parent sub,same,?_,?_⟩
  · intro mode
    have check := ok.mode
    simp [kind,mode] at check
    obtain ⟨⟨missing,empty⟩,fresh⟩ := check
    rw [same,ok.key]
    exact ⟨missing,empty,by rw [loc.key,missing]; rfl,fun e mem => (List.mem_append.mp mem).elim (fresh.1 e) (fresh.2 e)⟩
  · intro mode
    have check := ok.mode
    simp only [mode,kind,Bool.and_eq_true,beq_iff_eq] at check
    rw [same,ok.key]
    exact ⟨check.1,Option.isSome_iff_exists.mp check.2⟩

theorem binding_at (loc : Selected f s wire candidate d) (ok : Held f d h)
    {es} (sub : es <+: f.changes) :
    Consistent f.names (edit (f.atCut es) d.bind) ∧
      follow (edit (f.atCut es) d.bind) f.root d.path = some ⟨h.key,d.trail.used ++ [d.slot]⟩ := by
  have hit := (pending loc ok sub).1
  have valid := prior ok.index sub
  have path := named ok.index valid hit
  have test : agrees f.names d.bind = true := by
    simp [agrees,Destination.bind,Destination.slot,path,ok.label,Destination.path]
  refine ⟨preserve valid test,?_⟩
  have left : follow (edit (f.atCut es) d.bind) f.root d.parent = some d.trail := by
    apply congruent hit
    intro slot mem
    have no : slot ≠ d.slot := fun eq => ok.final (eq ▸ mem)
    exact if_neg no
  have right : follow (edit (f.atCut es) d.bind) d.trail.key [d.leaf] = some ⟨h.key,[d.slot]⟩ := by
    simp [follow,edit,Destination.bind,Destination.slot,ok.key]
  exact extends_at left right

theorem bound (loc : Selected f s wire candidate d) (ok : Held f d h) :
    Consistent f.names (created f d) ∧
      follow (created f d) f.root d.path = some ⟨h.key,d.trail.used ++ [d.slot]⟩ := by
  exact binding_at loc ok (List.prefix_refl _)

theorem no_alias (loc : Selected f s wire candidate d) (ok : Held f d h)
    {p a} (reached : follow (created f d) f.root p = some a)
    (key : a.key = h.key) : p = d.path :=
  unique_path ok.index (bound loc ok).1 (bound loc ok).1 reached (bound loc ok).2 key

theorem reject_edit (touch : ∃ e ∈ f.changes, e.slot ∈ d.trail.used ∨ e.slot = d.slot) :
    accepts f d h = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have ok := held.mp yes
  obtain ⟨e,mem,change⟩ := touch
  rcases change with touched | eq
  · have no := List.all_eq_true.mp ok.parent e mem
    simp [touched] at no
  · exact ok.stable e mem eq.symm

end WriteIdentity
