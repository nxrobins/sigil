import StreamBudget.Link
namespace StreamBudget
open StreamLine

variable {i : Image} {p : Policy} {b credit : Nat} {engine : Engine}
  {source : Bytes} {schedule : Schedule} {es : List Event} {r : Receipt}

theorem denied (chk : checked i = true) (word : b < 2^64) (no : ¬ Granted p)
    (engine : Engine) :
    inspect i engine p b [] = some ⟨⟨[],[],b,false⟩,.normal (.stop .denied)⟩ ∧
    ∀ e es, inspect i engine p b (e::es) = none := by
  obtain ⟨idle,never⟩ := no_grants no
  simp [inspect,chk,word,guard,idle,never,meter,finish]

theorem agreement {other : Image} (one : checked i = true) (two : checked other = true)
    (engine alt p b es) : inspect i engine p b es = inspect other alt p b es := by
  have same (r : Receipt) : inspect i engine p b es = some r ↔ inspect other alt p b es = some r := by
    rw [observed,observed,one,two]
  cases a : inspect i engine p b es with
  | some r => exact ((same r).mp a).symm
  | none =>
    cases h : inspect other alt p b es with
    | some r => rw [a] at same;exact (same r).mpr h
    | none => rfl

theorem legal (chk : checked i = true) (word : b < 2^64)
    (grant : Granted p) (engine credit schedule source) :
    ∃ r, inspect i engine p b (session p schedule credit source) = some r ∧
      verify i engine p b r.log.events r = true ∧
      r.log.events <+: session p schedule credit source ∧
      requests r.log.events ≤ 2*source.length+4 := by
  have generated := (emit_iff (engine:=engine) (schedule:=schedule) (source:=source)
    (fuel:=credit)).mpr ⟨chk,grant,rfl⟩
  obtain ⟨⟨s,exec⟩,nr,_⟩ := (guarantee chk).bounded _ _ _ _ _ _ generated
  have h := (checked_replay.mp exec).2
  have yes := (observed (engine:=engine) (b:=b)).mpr ⟨chk,word,s,h,rfl⟩
  obtain ⟨_,part,ok⟩ := names_prefix yes
  refine ⟨_,yes,ok,part,?_⟩
  obtain ⟨tail,eq⟩ := part
  rw [← eq,requests_append] at nr
  omega

theorem complete_iff (a : Granted p) (slots : 2*source.length+4 ≤ credit)
    (run : inspect i engine p b (session p schedule credit source) = some r) :
    (r.result = .normal (.stop .ok) ↔ debits (session p schedule credit source) ≤ b) ∧
    (r.result = .exhausted ↔ b < debits (session p schedule credit source)) := by
  have ext := (StreamLine.required a schedule slots).1
  have fee := Tight.no_cancel ext
  have ⟨eq,_,yes⟩ := names_prefix run
  rw [success_iff run,(exact_receipt yes).2.1,eq]
  exact ⟨by rw [fee];simp [ext],by rw [← fee];simpa only [shortage,decide_eq_true_eq] using cutoff b (session p schedule credit source)⟩

/-- Progressing input and output service force exact completion under
    the two independent budgets. No acceptance or success is assumed. -/
theorem required (chk : checked i = true) (a : Granted p) (word : b < 2^64)
    (slots : 2*source.length+4 ≤ credit) (enough : 2*source.length+1 ≤ b)
    (engine schedule) :
    ∃ r, inspect i engine p b (session p schedule credit source) = some r ∧
      r.result = .normal (.stop .ok) ∧
      verify i engine p b r.log.events r = true ∧
      r.log.events = session p schedule credit source ∧
      (view r.log.events).received <+: source ∧
      (view r.log.events).written = through source ∧
      (10 ∉ (view r.log.events).written → EndRead (view r.log.events)) ∧
      b = r.log.left + (through source).length + Tight.overhead r.log.events ∧
      requests r.log.events ≤ 2 * source.length + 4 ∧
      (∀ pre, pre <+: r.log.events → SoundPrefix p pre) := by
  obtain ⟨r,run,ok,_,bound⟩ := legal chk word a engine credit schedule source
  have raw := StreamLine.required a schedule slots
  have fee : debits (session p schedule credit source) ≤ b := by
    rw [← Tight.no_cancel raw.1]
    have generated : emit i engine p schedule credit source = some (session p schedule credit source) :=
      emit_iff.mpr ⟨chk,a,rfl⟩
    exact Nat.le_trans (upper _) (Nat.le_trans (total_fuel generated).1 enough)
  have complete := (complete_iff a slots run).1.mpr fee
  have eq := (names_prefix run).1.trans (funded (by rw [Tight.no_cancel raw.1];exact fee))
  obtain ⟨_,_,eof,paid⟩ := success ok complete rfl
  have out : (view r.log.events).written = through source := by rw [eq];exact raw.2.2.1
  rw [out] at paid
  exact ⟨_,run,complete,ok,eq,by rw [eq];exact raw.2.1,out,eof,paid,bound,
    fun _ part => (any_cut ok part).1⟩

theorem least (chk : checked i = true) (word : b < 2^64) (engine : Engine) (n : Nat) :
    (∀ p schedule source, Granted p → source.length = n →
      ∃ r, inspect i engine p b (session p schedule (2*n+4) source) = some r ∧
        r.result = .normal (.stop .ok)) ↔ 2*n+1 ≤ b := by
  constructor
  · intro all
    obtain ⟨r,run,done⟩ := all Tight.singleton (fun _ => {}) (List.replicate n 0)
      Tight.issued List.length_replicate
    have fee := (complete_iff Tight.issued (by simp) run).1.mp done
    exact (Tight.witness n).2.2 ▸ fee
  · intro enough p schedule source a size
    subst n
    obtain ⟨r,run,done,_⟩ := required chk a word (Nat.le_refl _) enough engine schedule
    exact ⟨r,run,done⟩

end StreamBudget
