import ReadRuntime.Return

namespace ReadRuntime
open CsvRead

def resumeGuest (r : Request) (h : Host) (m : Memory) (b : Nat) (x : Run) :
    Option Report := do
  let mem := (initial h r m).apply x.exit.journal
  let obs ← guest .csv mem.memory r.input.length x.exit.raw b
  let value ← extractAt mem.pages mem.memory obs.stop
  return .ran x.exit.history obs value

def run (r : Request) (h : Host) (m : Memory) (b : Nat) : Option Report := do
  if !r.category then return .refused
  let x ← machine h r m
  resumeGuest r h m b x

variable {h : Host} {r : Request} {m : Memory} {b : Nat}

theorem finish (pos : Placed h.arena r m) (cat : r.category = true)
    (stable : Stable (h.world r) r) (b) :
    resumeGuest r h m b (path h r) = invoke .csv r (h.world r) m b := by
  dsimp only [resumeGuest]
  rw [packed_reply,memory]
  cases res : (path h r).exit.result with
  | error e =>
    rw [error,host_error .csv m b (mediation cat h) res]
    have neg : -(e.code : Int) < 0 := (pack_error e).2.2
    simp [extractAt,show 0 < e.code by omega]
  | data p xs =>
    obtain ⟨_,lim,room⟩ := placed (mediation cat h) res
    have enough := (physical pos cat stable res).1
    have exe := execution .csv r.input.length b (p:=p) (by omega) lim (initialized m p xs)
    rw [from_file .csv m b (mediation cat h) res]
    change (do
      let obs ← guest .csv (install m p xs) r.input.length (packed p xs.length) b
      let result ← extractAt (after h r m).pages (install m p xs) obs.stop
      pure (.ran (path h r).exit.history obs result : Report)) = _
    rw [exe]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [fits_output enough room lim,select .csv p xs m b lim room]
    rfl

theorem refines (pos : Placed h.arena r m)
    (stable : Stable (h.world r) r) (b) :
    run r h m b = invoke .csv r (h.world r) m b := by
  cases cat : r.category
  · simp [run,cat,invoke,mediate]
  · simp only [run,cat,Bool.not_true,Bool.false_eq_true,if_false,executes pos]
    exact finish pos cat stable b

theorem required (pos : Placed h.arena r m)
    (stable : Stable (h.world r) r) {xs} (dom : Delivered r (h.world r) xs) (b) :
    run r h m b = some (.ran (path h r).exit.history
      ⟨if xs.length < b then .result (packed r.bump (header xs).length) else .exhausted,
        min (xs.length+1) b,(remember r.bump (xs.take b)).reverse⟩
      (if xs.length < b then .ok (header xs) else .fuel)) := by
  obtain ⟨hist,served,_,result⟩ := CsvRead.required m b stable dom
  rw [mediation dom.category h] at served
  exact (refines pos stable b).trans (by rw [Option.some.inj served]; exact result)

theorem delivered_iff (pos : Placed h.arena r m) (stable : Stable (h.world r) r) (b ys) :
    (∃ hist obs, run r h m b = some (.ran hist obs (.ok ys))) ↔
    ∃ xs, Delivered r (h.world r) xs ∧ xs.length < b ∧ ys = header xs := by
  rw [refines pos stable]
  exact successful_iff m b ys stable

end ReadRuntime
