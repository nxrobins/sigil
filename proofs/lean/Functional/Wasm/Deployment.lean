import Functional.Wasm.Review

namespace Functional.Wasm.Deployment
open Catalogue Review Security

/-- α stands for the deterministic fields of a typed certificate. This
    model checks equality. Only the trusted boundary can supply a fresh
    snapshot after solver-enabled compilation and linked v9 verification.
    Missing, interrupted or failed checks supply none. -/
structure Snapshot (α : Type) where
  record : List UInt8
  sections : Sections
  version : Nat
  evidence : α

structure Publication (α : Type) where
  frozen : Frozen
  held : Snapshot α

variable {α : Type}

def generation (d : Publication α) := d.frozen.policy.generation

def checked (d : Publication α) (fresh : Option (Snapshot α)) : Prop :=
  d.held.version = 9 ∧ fresh = some d.held

def approved (d : Publication α) : Prop :=
  d.frozen.Valid ∧ d.held.version = 9 ∧
    matchesContract d.frozen.policy.required d.held.sections = true

def install (d : Publication α) (bytes : List UInt8) (fresh : Option (Snapshot α)) : Prop :=
  bytes = d.frozen.original.companion ∧ d.frozen.Valid ∧ checked d fresh ∧
    matchesContract d.frozen.policy.required d.held.sections = true

/-- One controller, with distinct logical identifiers for overlapping
    readers. Reading a publication linearizes at the second retirement
    check under the read lock. A writer first closes admission, then waits
    for its readers to leave. No fairness or bound on that wait is assumed. -/
inductive State (α : Type) where
  | offline (last : Nat)
  | pending (next : Nat)
  | live (d : Publication α) (readers : List Nat)
  | closing (d : Publication α) (readers : List Nat)

inductive Event where
  | reserve | abandon | publish | retire | clear
  | enter (id : Nat)
  | leave (id : Nat)

inductive Step : State α → Event → State α → Prop where
  | reserve {g h} : g < h → h < 2^64 → Step (.offline g) .reserve (.pending h)
  | abandon {g} : Step (.pending g) .abandon (.offline g)
  | publish {d bytes fresh} : install d bytes fresh →
      Step (.pending (generation d)) .publish (.live d [])
  | enter {d readers i} : i ∉ readers →
      Step (.live d readers) (.enter i) (.live d (i :: readers))
  | leave {d readers i} : i ∈ readers →
      Step (.live d readers) (.leave i) (.live d (readers.erase i))
  | retire {d readers} : Step (.live d readers) .retire (.closing d readers)
  | drain {d readers i} : i ∈ readers →
      Step (.closing d readers) (.leave i) (.closing d (readers.erase i))
  | clear {d} : Step (.closing d []) .clear (.offline (generation d))

inductive Path : State α → List Event → State α → Prop where
  | nil (q) : Path q [] q
  | cons {q r s e es} : Step q e r → Path r es s → Path q (e :: es) s

def watermark : State α → Nat
  | .offline g | .pending g => g
  | .live d _ | .closing d _ => generation d

def sound : State α → Prop
  | .live d ids | .closing d ids => approved d ∧ ids.Nodup
  | _ => True

theorem watermark_mono {q r : State α} {events} (path : Path q events r) :
    watermark q ≤ watermark r := by
  induction path with
  | nil => exact Nat.le_refl _
  | cons step _ ih =>
    exact Nat.le_trans (by cases step <;> simp [watermark] <;> omega) ih

theorem sound_path {q r : State α} {events} (path : Path q events r)
    (h : sound q) : sound r := by
  induction path with
  | nil => exact h
  | cons step _ ih =>
    apply ih
    cases step with
    | publish ok => exact ⟨⟨ok.2.1,ok.2.2.1.1,ok.2.2.2⟩,List.nodup_nil⟩
    | enter free => exact ⟨h.1,List.nodup_cons.mpr ⟨free,h.2⟩⟩
    | leave | drain => exact ⟨h.1,h.2.erase _⟩
    | retire => exact h
    | _ => trivial

def retired (g : Nat) : State α → Prop
  | .offline h => g ≤ h
  | .pending h => g < h
  | .live d _ => g < generation d
  | .closing d _ => g ≤ generation d

theorem retirement_persists {g} {q r : State α} {events}
    (path : Path q events r) (closed : retired g q) : retired g r := by
  induction path with
  | nil => exact closed
  | cons step _ ih =>
    apply ih
    cases step <;> simp only [retired] at * <;> omega

theorem no_reentry {d t : Publication α} {readers ids events}
    (path : Path (.closing d readers) events (.live t ids)) :
    generation d < generation t :=
  retirement_persists (g := generation d) path (Nat.le_refl _)

theorem no_reuse {g} {d : Publication α} {ids events}
    (path : Path (.offline g) events (.live d ids)) : g < generation d :=
  retirement_persists (g := g) path (Nat.le_refl _)

theorem no_wrap {d : Publication α} {events ids}
    (path : Path (.offline (2^64-1)) events (.live d ids)) : False := by
  have gt := no_reuse path
  have lt : generation d < 2^64 := (sound_path path trivial).1.1.1.2.1
  omega

def holds (d : Publication α) (i : Nat) : State α → Prop
  | .live t ids | .closing t ids => t = d ∧ i ∈ ids
  | _ => False

theorem reader_preserved {q r : State α} {d i events}
    (path : Path q events r) (owns : holds d i q)
    (kept : Event.leave i ∉ events) : holds d i r := by
  induction path with
  | nil => exact owns
  | cons step _ ih =>
    simp only [List.mem_cons,not_or] at kept
    refine ih ?_ kept.2
    cases step with
    | enter => exact ⟨owns.1,List.mem_cons_of_mem _ owns.2⟩
    | leave | drain =>
      have ne := kept.1
      simp only [Event.leave.injEq] at ne
      exact ⟨owns.1,(List.mem_erase_of_ne ne).mpr owns.2⟩
    | retire => exact owns
    | _ => simp [holds] at owns

theorem drained {d : Publication α} {ids events g}
    (path : Path (.closing d ids) events (.offline g)) :
    ∀ i ∈ ids, Event.leave i ∈ events := by
  intro i hi
  apply Classical.byContradiction
  intro h
  exact reader_preserved (d := d) path ⟨rfl,hi⟩ h

def admits (d : Publication α) (f : Option (Snapshot α)) (a : Presented) (n b g : Nat) :=
  preflight d.frozen a n b g = .proceed ∧ checked d f

theorem install_iff {d : Publication α} {bytes f} :
    install d bytes f ↔ approved d ∧ bytes = d.frozen.original.companion ∧ f = some d.held := by
  simp only [install,approved,checked]
  grind

theorem active_approved {d : Publication α} {i q g events}
    (path : Path (.offline g) events q) (owns : holds d i q) : approved d := by
  have inv := sound_path path trivial
  cases q with
  | live | closing => exact owns.1 ▸ inv.1
  | _ => contradiction

theorem admits_iff {d : Publication α} (ok : approved d)
    (f : Option (Snapshot α)) (a : Presented) (n b g : Nat) :
    admits d f a n b g ↔
    (g = 0 ∧ n ≤ d.frozen.policy.limit ∧ sufficient d.frozen.policy.required n ≤ b ∧
     b ≤ d.frozen.policy.ceiling ∧ a = d.frozen.original) ∧ f = some d.held := by
  simp [admits,checked,eligible ok.1,ok.2.1]

/-- A reader holding the publication gets the same checked subject,
    contract and authority for every successfully selected invocation.
    This statement includes readers already inside when retirement begins. -/
structure Running (d : Publication α) : Prop where
  valid : approved d
  gate : ∀ f a n b g, admits d f a n b g ↔
    (g = 0 ∧ n ≤ d.frozen.policy.limit ∧ sufficient d.frozen.policy.required n ≤ b ∧
      b ≤ d.frozen.policy.ceiling ∧ a = d.frozen.original) ∧ f = some d.held
  calls : ∃ s, contract s = d.frozen.policy.required ∧ ModelSecurity s d.held.sections ∧
    ∀ f a (req : Wasm.Request) (xs : Array UInt8) b,
      admits d f a xs.size b req.grantCount →
      select req d.held.sections.inner = some (body s) →
      f = some d.held ∧ a = d.frozen.original ∧ req.grantCount = 0 ∧
        Completion s d.held.sections req xs b

theorem running {d : Publication α} {i q g events}
    (path : Path (.offline g) events q) (owns : holds d i q) : Running d := by
  have ok := active_approved path owns
  obtain ⟨s,eq,secure,calls⟩ := (Review.covers ok.2.2).subject
  refine ⟨ok,admits_iff ok,s,eq,secure,?_⟩
  intro f a req xs b gate sel
  exact ⟨gate.2.2,(calls _ ok.1 rfl xs).2 _ _ _ gate.1 sel⟩

theorem can_enter {d : Publication α} {g bytes f} (newer : g < generation d)
    (ok : install d bytes f) (i : Nat) :
    Path (.offline g) [.reserve,.publish,.enter i] (.live d [i]) :=
  .cons (.reserve newer ok.2.1.1.2.1) (.cons (.publish ok) (.cons (.enter (by simp)) (.nil _)))

structure Deployable (c : Contract) (w : Sections) : Prop where
  coverage : Covers c w
  monotone : ∀ {β : Type} {q r : State β} {events}, Path q events r →
    watermark q ≤ watermark r
  closed : ∀ {β : Type} {d t : Publication β} {readers ids events},
    Path (.closing d readers) events (.live t ids) → generation d < generation t
  reserved : ∀ {β : Type} {g} {d : Publication β} {ids events},
    Path (.offline g) events (.live d ids) → g < generation d
  exhausted : ∀ {β : Type} {d : Publication β} {events ids},
    Path (.offline (2^64-1)) events (.live d ids) → False
  barrier : ∀ {β : Type} {d : Publication β} {ids events g},
    Path (.closing d ids) events (.offline g) → ∀ i ∈ ids, Event.leave i ∈ events
  readers : ∀ {β : Type} {q r : State β} {d i events}, Path q events r → holds d i q →
    Event.leave i ∉ events → holds d i r
  current : ∀ {β : Type} {d : Publication β} {i q g events},
    Path (.offline g) events q → holds d i q → Running d
  start : ∀ {β : Type} (d : Publication β), d.frozen.Valid →
    d.frozen.policy.required = c → d.held.sections = w → d.held.version = 9 →
    ∀ g, g < generation d → ∀ i,
      Path (.offline g) [.reserve,.publish,.enter i] (.live d [i]) ∧ Running d ∧
      ∀ n ≤ d.frozen.policy.limit,
        admits d (some d.held) d.frozen.original n d.frozen.policy.ceiling 0

theorem deployable {c : Contract} {w : Sections} (ok : matchesContract c w = true) :
    Deployable c w := by
  refine ⟨Review.covers ok,watermark_mono,no_reentry,no_reuse,no_wrap,drained,
    reader_preserved,running,?_⟩
  intro β d valid required same version g newer i
  have good : approved d := ⟨valid,version,by rw [same,required]; exact ok⟩
  have gate : install d d.frozen.original.companion (some d.held) :=
    install_iff.mpr ⟨good,rfl,rfl⟩
  have path := can_enter newer gate i
  exact ⟨path,running (i := i) path ⟨rfl,by simp⟩,
    fun n le => ⟨whole_domain valid n le,version,rfl⟩⟩

end Functional.Wasm.Deployment
