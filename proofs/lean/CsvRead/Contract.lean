import CsvRead.Memory
import CsvRead.Safety

namespace CsvRead

inductive Report where
  | refused
  | ran (history : History) (machine : Observation) (answer : Outcome)
  deriving DecidableEq, Repr

def Report.events : Report → List Event
  | .refused => []
  | .ran h _ _ => h.events

def store (m : Memory) : Response → Memory
  | .error _ => m
  | .data p xs => install m p xs

/-- The initialized guest has the path at 1024. No guest instruction
    observes memory after an error. Earlier host writes are recorded in h. -/
def invoke (d : Reader) (r : Request) (w : World) (m : Memory) (b : Nat) : Option Report := do
  let some h := mediate r w | return .refused
  let heap := store m h.result
  let o ← guest d heap r.input.length h.result.raw b
  let out ← extract heap o.stop
  return .ran h o out

def describe (d : Reader) (b : Nat) (h : History) : Report :=
  match h.result with
  | .error e => .ran h ⟨.result (-(e.code : Int)),0,[]⟩ (.hostError e.code)
  | .data p xs => .ran h (expected d p b xs)
      (if xs.length < b then .ok (before d xs) else .fuel)

variable {r : Request} {w : World} {h : History}

theorem placed {p xs} (m : mediate r w = some h) (ok : h.result = .data p xs) :
    p = r.bump ∧ xs.length ≤ fileLimit ∧ p + xs.length ≤ memoryLimit := by
  obtain ⟨_,law⟩ := exact_history.mp m
  cases law with
  | reading rights a =>
    cases a with
    | success _ lim _ =>
      change Response.data _ _ = _ at ok
      cases ok
      exact ⟨rfl,lim,space rights.bounded lim⟩
    | _ => contradiction
  | _ => contradiction

theorem host_error (d mem b) (m : mediate r w = some h) {e}
    (fail : h.result = .error e) :
    invoke d r w mem b = some (.ran h ⟨.result (-(e.code : Int)),0,[]⟩ (.hostError e.code)) := by
  have neg : 0 < e.code := by simpa [Response.raw] using (pack_error e).2.2
  simp [invoke,m,fail,error,extract,neg]

theorem finish_with (d mem b) (m : mediate r w = some h) (ans : Response)
    (data : h.result = ans) (obs : Observation) (value : Outcome)
    (run : guest d (store mem ans) r.input.length ans.raw b = some obs)
    (out : extract (store mem ans) obs.stop = some value) :
    invoke d r w mem b = some (.ran h obs value) := by
  simp [invoke,m,data,run,out]

theorem select (d p xs mem b) (lim : List.length xs ≤ fileLimit)
    (room : p + xs.length ≤ memoryLimit) :
    extract (install mem p xs) (expected d p b xs).stop =
      some (if xs.length < b then .ok (before d xs) else .fuel) := by
  have ans : before d xs <+: xs := List.takeWhile_prefix _
  by_cases funds : xs.length < b
  · simp only [expected,if_pos funds]
    exact readback (initialized mem p xs) room lim ans
  · simp only [expected,if_neg funds]
    rfl

theorem from_file (d mem b) (m : mediate r w = some h) {p xs}
    (data : h.result = .data p xs) :
    invoke d r w mem b = some (.ran h (expected d p b xs)
      (if xs.length < b then .ok (before d xs) else .fuel)) := by
  obtain ⟨_,lim,room⟩ := placed m data
  have installed := initialized mem p xs
  have base : p ≤ memoryLimit := by omega
  have run := execution d r.input.length b base lim installed
  exact finish_with d mem b m _ data _ _ run (select d p xs mem b lim room)

theorem total (d r w mem b) :
    invoke d r w mem b = some ((mediate r w).elim .refused (describe d b)) := by
  cases a : mediate r w with
  | none => simp [invoke,a,Option.elim]
  | some h =>
    simp only [Option.elim,describe]
    cases res : h.result with
    | error e => exact host_error d mem b a res
    | data p xs => exact from_file d mem b a res

theorem authorized_prefix (d mem b) (stable : Stable w r)
    {rep es} (actual : invoke d r w mem b = some rep) (cut : es <+: rep.events) :
    Safe r w es := by
  rw [total] at actual
  cases m : mediate r w with
  | none =>
    simp [m,Option.elim] at actual
    subst rep
    simp [Report.events] at cut
    simp [Safe,cut]
  | some h =>
    have hist : rep.events = h.events := by
      simp [m,Option.elim] at actual
      subst rep
      unfold describe
      cases h.result <;> rfl
    exact every_prefix m stable (hist ▸ cut : es <+: h.events)

/-- The service statement refers to the delivered bytes, actual pointer
    and one coherent history. The exact debit and read sequence are
    independent of the position of the first terminator. -/
theorem successful_iff (mem b ys) (stable : Stable w r) :
    (∃ h obs, invoke .csv r w mem b = some (.ran h obs (.ok ys))) ↔
      ∃ xs, Delivered r w xs ∧ xs.length < b ∧ ys = header xs := by
  constructor
  · rintro ⟨h,obs,run⟩
    rw [total] at run
    cases m : mediate r w with
    | none => simp [m,Option.elim] at run
    | some t =>
      cases res : t.result with
      | error e => simp [m,Option.elim,describe,res] at run
      | data p xs =>
        have dom := ((delivered stable).mp ⟨_,m,res⟩).2
        by_cases paid : xs.length < b
        · simp [m,Option.elim,describe,res,paid,physical_line] at run
          exact ⟨xs,dom,paid,run.2.2.symm⟩
        · simp [m,Option.elim,describe,res,paid] at run
  · rintro ⟨xs,dom,paid,rfl⟩
    obtain ⟨t,m,dat⟩ := (delivered stable).mpr ⟨rfl,dom⟩
    have run := from_file .csv mem b m dat
    rw [if_pos paid, physical_line] at run
    exact ⟨_,_,run⟩

theorem required (mem b) {xs} (stable : Stable w r) (dom : Delivered r w xs) :
    ∃ h, mediate r w = some h ∧ h.result = .data r.bump xs ∧
      invoke .csv r w mem b = some (.ran h
        ⟨if xs.length < b then .result (packed r.bump (header xs).length) else .exhausted,
          min (xs.length+1) b, (remember r.bump (xs.take b)).reverse⟩
        (if xs.length < b then .ok (header xs) else .fuel)) := by
  obtain ⟨t,m,dat⟩ := (delivered stable).mpr ⟨rfl,dom⟩
  exact ⟨t,m,dat,by simpa [expected,physical_line] using from_file .csv mem b m dat⟩

end CsvRead
