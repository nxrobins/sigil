import WriteShim.Prefix

namespace WriteShim
open FileWrite

/-- Stable subscriber choices at the two distinct call sites. The
    entry's Allowed field is a constant, independent of any grant. -/
structure Hooks where
  compiled : Bool
  entry : Bool
  exit : Bool
  deriving Repr, DecidableEq

inductive Signal where
  | entryAllowed | exit (code : Int) (bytes : Nat)
  deriving Repr, DecidableEq

def signal (x : Hooks) : Action → Option Signal
  | .model (.mediate .enter) => if x.compiled && x.entry then some .entryAllowed else none
  | .exit v n => if x.compiled && x.exit then some (.exit v n) else none
  | _ => none

def listen (x : Hooks) (log : List Action) := log.filterMap (signal x)

def events (x : Hooks) (ends : List (Int × Nat)) : List Signal :=
  (if x.compiled && x.entry then [.entryAllowed] else []) ++
    if x.compiled && x.exit then ends.map (fun p => .exit p.1 p.2) else []

theorem silent (a b log) : listen ⟨false,a,b⟩ log = [] := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    unfold listen at ih ⊢
    have quiet : signal ⟨false,a,b⟩ x = none := by unfold signal; split <;> rfl
    rw [List.filterMap_cons,quiet]; exact ih

theorem after_entry {log} (x : Hooks) (unique : .mediate .enter ∉ erase log) :
    listen x log =
      if x.compiled && x.exit then (diagnostics log).map (fun p => Signal.exit p.1 p.2) else [] := by
  induction log with
  | nil => simp [listen,diagnostics]
  | cons item rest ih =>
    have tail : Entry.mediate .enter ∉ erase rest := by
      intro mem; apply unique
      exact List.mem_filterMap.mpr (by
        obtain ⟨a,h,v⟩ := List.mem_filterMap.mp mem
        exact ⟨a,List.mem_cons_of_mem _ h,v⟩)
    have first : item ≠ .model (.mediate .enter) := by
      intro eq; subst item; exact unique (List.mem_filterMap.mpr ⟨.model (.mediate .enter),by simp,rfl⟩)
    have eq : signal x item = if x.compiled && x.exit then
        (diagnostic item).map (fun p => Signal.exit p.1 p.2) else none := by
      unfold signal
      split
      · contradiction
      · rfl
      · simp only [diagnostic]; split <;> first | contradiction | simp
    have next := ih tail
    unfold listen diagnostics at next ⊢
    rw [List.filterMap_cons,eq,List.filterMap_cons,next]
    by_cases on : (x.compiled && x.exit) = true <;> cases diagnostic item <;> simp [on]

theorem one_entry (r w ts) :
    Entry.mediate .enter ∉ (history r w ts).tail := by
  have safe (d : Decision) : Entry.mediate .enter ∉ tail ts d := by
    cases d <;> simp [tail]
  unfold history mediate
  split
  · simp [tail]
  next name xs _ =>
    split
    · simp [tail]
    · simp [tail]
    · split <;> simp [FileWrite.checked,safe]

theorem trace {c : Call} {r : Result} (rel : Relates c r) (x) :
    listen x r.log = events x (exits c.request.guest.body.len.toInt.toNat
      (history c.request c.world c.turns)) := by
  have start := rel.2.2.2
  have eraseEq := rel.1
  rw [← rel.2.2.1]
  cases h : r.log with
  | nil => simp [h] at start
  | cons a rest =>
    simp [h] at start
    subst a
    have tail := one_entry c.request c.world c.turns
    rw [← eraseEq,h] at tail
    change Entry.mediate .enter ∉ erase rest at tail
    have after := after_entry x tail
    unfold listen at after ⊢
    rw [List.filterMap_cons,after]
    simp only [events,signal,diagnostics,List.filterMap_cons,diagnostic]
    by_cases on : (x.compiled && x.entry) = true <;> simp [on]

end WriteShim
