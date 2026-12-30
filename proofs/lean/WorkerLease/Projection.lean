import WorkerLease.Machine

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def project (d : Endpoint) (s : Slot) : Deployment.State Bytes :=
  match s.mode with
  | .owned | .taken => .live d s.readers
  | .retiring => .closing d s.readers
  | .cleared => .offline (generation d)

/-- Flags, the first load, pre-entry guards and lease observations
    have no visible deployment event. Only the guarded second load
    can create an abstract reader. -/
def events (s : Slot) : Op → List Event
  | .second i => if accepting s.mode then [.enter i] else []
  | .leave i => if s.mode = .cleared then [] else [.leave i]
  | .retire => [.retire]
  | .clear => [.clear]
  | _ => []

def trace : Slot → List Op → List Event
  | _, [] => []
  | s, op :: ops => events s op ++ trace (advance s op) ops

theorem compose {q r t : Deployment.State Bytes} {xs ys}
    (a : Deployment.Path q xs r) (b : Deployment.Path r ys t) :
    Deployment.Path q (xs ++ ys) t := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem simulate (d : Endpoint) (s : Slot) (op : Op) (ok : enabled s op = true) :
    Deployment.Path (project d s) (events s op) (project d (advance s op)) := by
  cases op with
  | upgrade | first | lock | poisoned | probe =>
    cases h : s.mode <;> simp [project,events,advance,h] <;> exact .nil _
  | take =>
    simp [enabled] at ok
    simp [project,events,advance,ok]
    exact .nil _
  | retire =>
    simp [enabled] at ok
    simp [project,events,advance,ok]
    exact .cons .retire (.nil _)
  | clear =>
    simp [enabled] at ok
    simp [project,events,advance,ok.1.1,ok.2]
    exact .cons .clear (.nil _)
  | second i =>
    simp [enabled] at ok
    cases h : s.mode <;> simp [project,events,advance,accepting,h]
    · exact .cons (.enter ok.2) (.nil _)
    · exact .cons (.enter ok.2) (.nil _)
    · exact .nil _
    · exact .nil _
  | leave i =>
    simp [enabled] at ok
    cases h : s.mode <;> simp [project,events,advance,h]
    · exact .cons (.leave ok) (.nil _)
    · exact .cons (.leave ok) (.nil _)
    · exact .cons (.drain ok) (.nil _)
    · exact .nil _

theorem path (d : Endpoint) {s t : Slot} {ops} (run : replay s ops = some t) :
    Deployment.Path (project d s) (trace s ops) (project d t) := by
  induction ops generalizing s with
  | nil =>
    simp [replay] at run
    subst t
    exact .nil _
  | cons op ops ih =>
    obtain ⟨ok,tail⟩ := cons_iff.mp run
    exact compose (simulate d s op ok) (ih tail)

theorem no_leave {i : Nat} {ops} (h : Op.leave i ∉ ops) (s : Slot) :
    Event.leave i ∉ trace s ops := by
  induction ops generalizing s with
  | nil => simp [trace]
  | cons op ops ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [trace,List.mem_append,not_or]
    refine ⟨?_,ih h.2 _⟩
    cases op <;> simp [events] at *
    grind

theorem retained {d : Endpoint} {s t : Slot} {i ops}
    (owns : holds d i (project d s)) (run : replay s ops = some t) (keep : Op.leave i ∉ ops) :
    holds d i (project d t) :=
  reader_preserved (path d run) owns (no_leave keep _)

theorem live_reader {d : Endpoint} {s : Slot} {i}
    (owns : holds d i (project d s)) : i ∈ s.readers ∧ s.mode ≠ .cleared := by
  cases h : s.mode <;> simp [holds,project,h] at owns ⊢ <;> exact owns

end WorkerLease
