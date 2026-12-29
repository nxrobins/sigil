import CsvRead.Contract

namespace CsvRead

/-- A behavioural contract independent of the gate and of both instruction
    streams. Only complete, coherent traces may yield a success. -/
def Meets (d : Reader) : Prop :=
  ∀ r w mem b, Stable w r →
    (∀ ys, (∃ h obs, invoke d r w mem b = some (.ran h obs (.ok ys))) ↔
      ∃ xs, Delivered r w xs ∧ xs.length < b ∧ ys = header xs) ∧
    (∀ rep es, invoke d r w mem b = some rep → es <+: rep.events → Safe r w es) ∧
    (∀ xs, Delivered r w xs →
      ∃ h, mediate r w = some h ∧ h.result = .data r.bump xs ∧
        invoke d r w mem b = some (.ran h
          ⟨if xs.length < b then .result (packed r.bump (header xs).length) else .exhausted,
            min (xs.length+1) b, (remember r.bump (xs.take b)).reverse⟩
          (if xs.length < b then .ok (header xs) else .fuel))) ∧
    (∀ h e, mediate r w = some h → h.result = .error e →
      invoke d r w mem b = some (.ran h ⟨.result (-(e.code : Int)),0,[]⟩ (.hostError e.code))) ∧
    (mediate r w = none → invoke d r w mem b = some .refused)

theorem correct : Meets .csv := by
  intro r w mem b stable
  exact ⟨fun ys => successful_iff mem b ys stable,
    fun _ _ => authorized_prefix _ mem b stable,
    fun _ => required mem b stable,
    fun _ _ m fail => host_error _ mem b m fail,
    fun blocked => by simp [invoke,blocked]⟩

namespace Sample

def request : Request := ⟨[97,47,98],[[[97]]],false⟩
def obj : Object := ⟨[[97],[98]],7⟩
def payload : Bytes := [97,44,98,10,120,10]
def source : World := ⟨fun _ => some obj, fun _ => .complete obj payload, .written⟩

theorem stable : Stable source request := by
  intro s o a _ found _ opened
  have h1 : obj = o := Option.some.inj found
  have h2 : obj = a := Option.some.inj opened
  exact h2.symm.trans h1

theorem delivered_bytes : Delivered request source payload := by
  refine ⟨by decide +kernel,⟨"a/b",obj,?_,rfl⟩,by decide,rfl⟩
  exact ⟨by decide,by decide +kernel,rfl,[[97]],by decide,[[98]],rfl⟩

def memory : Memory := install empty 1024 request.input

theorem placement : Holds memory 1024 request.input := initialized _ _ _

theorem counterexample : ¬Meets .comma := by
  intro hypothetical
  obtain ⟨h,m,dat,must⟩ :=
    (hypothetical request source memory 7 stable).2.2.1 payload delivered_bytes
  have also := from_file .comma memory 7 m dat
  have funded : payload.length < 7 := by decide
  rw [if_pos funded] at also must
  have eq := Report.ran.inj (Option.some.inj (also.symm.trans must))
  exact (by decide +kernel : before .comma payload ≠ header payload) (Outcome.ok.inj eq.2.2)

end Sample

/-- Only these two pairs have a guest interpretation here. Recognition of
    the diagnostic mutant is useful for comparison, never for admission. -/
def check (raw : Image) : Bool := identify raw == some .csv

theorem sound {raw} :
    check raw = true ↔ ∃ d, raw = image d ∧ Meets d := by
  simp only [check,beq_iff_eq,identity]
  constructor
  · intro eq; exact ⟨.csv,eq,correct⟩
  · rintro ⟨d,rfl,spec⟩
    cases d with
    | csv => rfl
    | comma => exact False.elim (Sample.counterexample spec)

theorem only_original {raw} : check raw = true ↔ raw = image .csv := by
  simp only [check,beq_iff_eq,identity]

theorem changed {raw} (edit : raw ≠ image .csv) : check raw = false :=
  Bool.eq_false_iff.mpr fun ok => edit (only_original.mp ok)

theorem refused_mutant : check (image .comma) = false := changed (Ne.symm distinct)

end CsvRead
