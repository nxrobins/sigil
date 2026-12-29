import WorkerRequest.Success

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Attempted where
  call : Call
  grants : Grants
  env : Conditions
  session : Session

def localSample (d : Endpoint) (x : Attempted) : Sample Bytes :=
  ⟨x.call,x.grants,x.env,observe d x.call (parent d x.session)⟩

def fullSample (d : Endpoint) (x : Attempted) : Sample Bytes :=
  ⟨x.call,x.grants,x.env,observe d x.call (history d x.call x.session)⟩

/-- The ghost comparison may be erased across the entire history.
    The premise on the pipe is needed only after dispatch is reached,
    with the effective lease bit for the current position. -/
inductive Connected (d : Endpoint) : Bool → List Attempted → Prop where
  | nil (live) : Connected d live []
  | cons {live x rest} :
    (Ready d x.call x.grants (effective live x.env) → Transfer d x.call x.session) →
    Connected d (Admission.next d.frozen live x.call x.grants x.env) rest →
    Connected d live (x :: rest)

theorem serial {d : Endpoint} {r : Binding.Record} {host live calls}
    (bound : Bound d r host) (connected : Connected d live calls) :
    series d live (calls.map (fullSample d)) = series d live (calls.map (localSample d)) := by
  induction connected with
  | nil => rfl
  | @cons live x tail pipe _ ih =>
    have eq : decideCall d x.call x.grants (effective live x.env) (history d x.call x.session) =
        decideCall d x.call x.grants (effective live x.env) (parent d x.session) := by
      by_cases begun : Ready d x.call x.grants (effective live x.env)
      · exact same_parent bound (pipe begun) _ _
      unfold Ready at begun
      unfold decideCall Admission.run
      cases start : beginCall d.frozen x.call x.grants (effective live x.env) with
      | some p => cases p; rfl
      | none =>
        cases prep : prepare (effective live x.env) with
        | none => exact False.elim (begun ⟨start,prep⟩)
        | some p => cases p; rfl
    unfold decideCall at eq
    simp only [List.map_cons,series,fullSample,localSample,eq,ih]

def projected (d : Endpoint) (x : Attempted) : Round Bytes :=
  ⟨x.call,x.grants,x.env,parent d x.session⟩

def publicHistory (d : Endpoint) (live : Bool) (xs : List Attempted) :=
  let traces := series d live (xs.map (fullSample d))
  (traces.1.map Trace.decision,traces.2)

theorem projection {d : Endpoint} {r : Binding.Record} {host live calls}
    (bound : Bound d r host) (connected : Connected d live calls) :
    publicHistory d live calls = visible d live (calls.map (projected d)) := by
  unfold publicHistory visible
  rw [serial bound connected,List.map_map]
  rfl

theorem paired {d : Endpoint} {r : Binding.Record} {host live left right}
    (bound : Bound d r host) (a : Connected d live left) (b : Connected d live right)
    (pair : Aligned d (left.map (projected d)) (right.map (projected d))) :
    publicHistory d live left = publicHistory d live right := by
  rw [projection bound a,projection bound b,visible_eq pair]
end WorkerRequest
