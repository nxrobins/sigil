import StreamLine.Guest
import StreamLine.Cancellation

namespace StreamLine

/-- Replay with an actual modeled guest result, including the terminating
    empty read. The guest receives a byte buffer and no session identity. -/
def offer (ys : Bytes) : Option Task :=
  if ys.isEmpty then some .closeIn else some (.write ys (ys.contains 10))

def guestStep (i : Image) (engine : Engine) (p : Policy) (s : State) (e : Event) :
    Option State :=
  match s,e with
  | .pending n .read false, .commit k op xs => do
    guard (k = n ∧ op = request p .read ∧ legal p .read xs)
    let (ys,_) ← evaluate i engine xs.toArray
    return .held n (offer ys) false
  | _,_ => step p s e

def guestRun (i : Image) (engine : Engine) (p : Policy) (s : State) :
    List Event → Option State
  | [] => some s
  | e :: es => (guestStep i engine p s e).bind fun next => guestRun i engine p next es

def execute (i : Image) (engine : Engine) (p : Policy) (es : List Event) :
    Option State :=
  if checked i then guestRun i engine p (beginRun p) es else none

variable {i : Image} {p : Policy} {engine : Engine} {es : List Event} {s : State}

theorem offer_eq (xs : Bytes) : offer (through xs) = advance .read xs := by
  have hit : (through xs).contains 10 = xs.contains 10 := by
    simp [through_lf]
  simp only [offer,advance,hit,scan_eq]
  cases xs <;> rfl

theorem event_eq (h : checked i = true) (a : Granted p) (engine s e) :
    guestStep i engine p s e = step p s e := by
  cases s with
  | pending n t c =>
    cases c with
    | true => cases t <;> cases e <;> rfl
    | false =>
      cases t with
      | read =>
        cases e with
        | commit k op xs =>
          by_cases ok : k = n ∧ op = request p .read ∧ legal p .read xs = true
          · have fit : xs.length ≤ p.capacity := (transfer ok.2.2)
            have out := chunk h engine xs (Nat.le_trans fit a.2.2.2.2)
            simp [guestStep,step,guard,ok.1,ok.2.1,ok.2.2,out,offer_eq]
          · simp only [guestStep,step,guard,if_neg ok]; rfl
        | _ => rfl
      | _ => cases e <;> rfl
  | _ => cases e <;> rfl

theorem correspondence (h : checked i = true) (engine p es) :
    execute i engine p es = replay p es := by
  simp only [execute,h,if_true,replay]
  by_cases a : Granted p
  · generalize beginRun p = s
    induction es generalizing s with
    | nil => rfl
    | cons e es ih => simp only [guestRun,run,event_eq h a,ih]
  · rw [beginRun,if_neg a]
    cases es with
    | nil => rfl
    | cons e => cases e <;> rfl

theorem checked_replay :
    execute i engine p es = some s ↔ checked i = true ∧ replay p es = some s := by
  cases h : checked i with
  | true => simp [correspondence h]
  | false => simp [execute,h]

/-- A claimed success is checked against the committed output, never the
    buffer most recently offered. This offline result carries no authority. -/
def acceptsOutput (i : Image) (engine : Engine) (p : Policy) (es : List Event)
    (reported : Bytes) :=
  decide (execute i engine p es = some (.stop .ok) ∧ (view es).written = reported)

theorem accepted_output {reported} (h : acceptsOutput i engine p es reported = true) :
    checked i = true ∧ Success es ∧ (∀ cut, cut <+: es → SoundPrefix p cut) ∧
    reported = through (view es).received ∧ (10 ∉ reported → EndRead (view es)) := by
  obtain ⟨tr,rfl⟩ := of_decide_eq_true h
  obtain ⟨chk,ok⟩ := checked_replay.mp tr
  exact ⟨chk,success ok,fun _ => every_cut ok,(success ok).2⟩

theorem must_accept {source : Bytes} {fuel : Nat} (h : checked i = true)
    (a : Granted p) (schedule : Schedule) (enough : 2 * source.length + 4 ≤ fuel) (engine) :
    let events := session p schedule fuel source
    acceptsOutput i engine p events (through source) = true ∧
    (view events).received <+: source ∧ requests events ≤ 2 * source.length + 4 := by
  obtain ⟨ok,part,out,_⟩ := required a schedule enough
  exact ⟨decide_eq_true ⟨checked_replay.mpr ⟨h,ok⟩,out⟩,part,request_bound a schedule fuel source⟩

end StreamLine
