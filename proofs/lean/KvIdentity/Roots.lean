import KvIdentity.Media
import WriteIdentity.Directory

namespace KvIdentity
open KeyValue
open ReadProvider (Edit follow apart Trail normal)

/-- Resolved directory names are supplied by the host. Regular files
    are in Disk. No edit may affect the selected bindings during a call. -/
structure Directory where
  root : Nat
  names : WriteIdentity.Names
  entries : List Edit
  changes : List Edit

def Directory.system (f : Directory) : WriteIdentity.System :=
  ⟨f.root,f.names,f.entries,f.changes,fun _ => none⟩

structure Grant where
  label : String
  path : FileWrite.Path
  id : Nat
  deriving DecidableEq, Repr

structure Context where
  dirs : Directory
  reads : List Grant
  writes : List Grant
  digest : Octets → Digest

def entry (g : Grant) := (g.label,g.id)

def Context.policy (x : Context) : Policy :=
  ⟨x.reads.map entry,x.writes.map entry,fun k => stem (x.digest k)⟩

def Context.list (x : Context) : Op → List Grant
  | .get => x.reads
  | .put _ | .delete => x.writes

def pick (gs : List Grant) (name : String) := gs.find? (fun g => g.label == name)
def choose (x : Context) (i : Intent) := pick (x.list i.op) i.label

theorem projected (gs : List Grant) (label : String) :
    first label (gs.map entry) = (pick gs label).map Grant.id := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases eq : g.label = label
    · simp [first,entry,pick,List.find?,eq]
    · have test : (g.label == label) = false := by simp [eq]
      simp only [List.map_cons,entry,first,if_neg eq,pick,List.find?,test]
      exact ih

theorem selected (x : Context) (i : Intent) :
    first i.label (x.policy.roots i.op) = (choose x i).map Grant.id := by
  have eq : x.policy.roots i.op = (x.list i.op).map entry := by
    cases h : i.op <;> rfl
  rw [eq,projected]; rfl

theorem earliest {x i g} : choose x i = some g ↔
    g.label = i.label ∧ ∃ before after, x.list i.op = before ++ g :: after ∧
      ∀ h ∈ before, h.label ≠ i.label := by
  simp [choose,pick,List.find?_eq_some_iff_append]

theorem permission {x : Context} {c i s} :
    Permitted x.policy c i s ↔ decode c = .ok i ∧
      ∃ g, choose x i = some g ∧ s = ⟨g.id,stem (x.digest i.key)⟩ := by
  constructor
  · rintro ⟨decoded,name,order⟩
    have hit := (ordered i.label (x.policy.roots i.op) s.root).mpr order
    rw [selected,Option.map_eq_some_iff] at hit
    obtain ⟨g,found,id⟩ := hit
    refine ⟨decoded,g,found,?_⟩
    cases s
    simp [Context.policy] at id name
    simp [id,name]
  · rintro ⟨dec,g,found,rfl⟩
    exact ⟨dec,rfl,(ordered ..).mp (by rw [selected,found]; rfl)⟩

def free (f : Directory) (addr : Address) :=
  (f.system.tree addr).isNone && f.changes.all (fun e => addr != e.slot)

def needed : Op → Role → Bool
  | .put _,_ => true
  | _,.value => true
  | _,.temp => false

def safeAt (f : Directory) (g : Grant) (s : Slot) (op : Op) :=
  WriteIdentity.indexed f.system && normal g.path &&
    (match follow f.system.tree f.root g.path with
    | none => false
    | some a => a.key == g.id && apart a f.changes) &&
    free f (site s .value) && (!needed op .temp || free f (site s .temp))

def ready (x : Context) (c : Call) :=
  match gate x.policy c with
  | .selected i s => (choose x i).any (fun g => safeAt x.dirs g s i.op)
  | _ => true

structure Located (f : Directory) (g : Grant) (s : Slot) (op : Op) : Prop where
  index : WriteIdentity.indexed f.system = true
  clean : normal g.path = true
  route : ∃ a : Trail, follow f.system.tree f.root g.path = some a ∧
    a.key = g.id ∧ apart a f.changes = true
  vacant : ∀ r, needed op r = true → free f (site s r) = true

theorem located {f g s op} (h : safeAt f g s op = true) : Located f g s op := by
  simp only [safeAt,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨idx,clean⟩,ok⟩,pub⟩,tmp⟩ := h
  refine ⟨idx,clean,?_,?_⟩
  · split at ok
    · contradiction
    · rename_i a hit
      simp at ok
      exact ⟨_,hit,ok⟩
  · intro r need
    cases r
    · exact pub
    · exact tmp.resolve_left (by simp [need])

theorem fixed {f g s op} (held : Located f g s op)
    {edits} (part : edits <+: f.changes) :
    (∃ a : Trail, follow (f.system.atCut edits) f.root g.path = some a ∧ a.key = g.id) ∧
    f.names g.id = some g.path ∧
    ∀ r, needed op r = true → f.system.atCut edits (site s r) = none := by
  obtain ⟨a,start,key,guarded⟩ := held.route
  have path := ReadProvider.protected_prefix start guarded part
  refine ⟨⟨a,path,key⟩,?_,?_⟩
  · rw [← key]
    exact WriteIdentity.named held.index (WriteIdentity.prior held.index part) path
  · intro r need
    have freeSite := held.vacant r need
    simp only [free,Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true,
      bne_iff_ne] at freeSite
    exact (ReadProvider.untouched _ (fun e mem => freeSite.2 e (part.subset mem))).trans freeSite.1

end KvIdentity
