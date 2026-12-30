import StreamController.Incremental
import StreamController.OutputBound

namespace StreamController
open StreamLine StreamBudget

/-- Service controls have no operation, endpoint or payload field.
    A zero transfer limit is invalid, including at EOF. -/
inductive Pulse
  | issue (ticket : Nat)
  | delay (ticket : Nat)
  | transfer (ticket limit : Nat)
  | reply (ticket : Nat) (ok : Bool)
  | cancel
  deriving Repr, DecidableEq

structure Memory where
  rest : Bytes
  sink : Bytes := []
  deriving Repr, DecidableEq

def bytes (p : Policy) (m : Memory) (limit : Nat) : Task → Bytes
  | .read => m.rest.take (min p.capacity limit)
  | .write buf _ => buf.take limit
  | _ => []

def change (m : Memory) : Event → Memory
  | .commit _ (.read ..) xs => {m with rest := m.rest.drop xs.length}
  | .commit _ (.write ..) xs => {m with sink := m.sink ++ xs}
  | _ => m

def select (p : Policy) (m : Memory) (s : State) : Pulse → Option Event
  | .issue k => match s with
    | .ready _ t => some (.ask k (request p t))
    | _ => none
  | .transfer k q => match s with
    | .pending _ t _ =>
      if 0 < q then some (.commit k (request p t) (bytes p m q t)) else none
    | _ => none
  | .delay k => some (.delay k)
  | .reply k ok => some (.reply k ok)
  | .cancel => some .cancel

/-- Use the paid guest answer to construct the next write. In the
    exhausted case the tagged balance suppresses every successor. -/
def submit (g : Guest) (p : Policy) (f : Online.Frame) (x : Event) :
    Option (Online.Frame × List Call) :=
  match f,x with
  | (.pending n .read false,.active b),.commit k op xs => do
    guard (k = n ∧ op = request p .read ∧ legal p .read xs = true)
    let z ← g xs b
    let cs := [Call.mk k b xs z]
    match z.answer with
    | some ys => return ((.held n (offer ys) false,.active z.remaining),cs)
    | none => return ((.held n (advance .read xs) false,.exhausted z.remaining),cs)
  | _,_ => Online.feed p g f x

theorem submitted {i : Image} {p : Policy} (valid : checked i = true) (a : Granted p)
    (e : Engine) (f x) :
    submit (invoke i e) p f x = Online.feed p (invoke i e) f x := by
  obtain ⟨s,m⟩ := f
  cases s with
  | pending n t c =>
    cases t <;> cases c <;> cases m <;> cases x <;> try rfl
    rename_i b k op xs
    by_cases ok : k = n ∧ op = request p .read ∧ legal p .read xs = true
    · obtain ⟨rfl,rfl,legal⟩ := ok
      have fit : xs.length ≤ 4096 := Nat.le_trans (transfer legal) a.2.2.2.2
      by_cases enough : demand xs ≤ b <;>
        simp [submit,Online.feed,Online.tick,getRead,request,step,guard,legal,
          exact_guest valid e fit,predict,enough,offer_eq]
    · simp only [submit,Online.feed,step,guard,if_neg ok];rfl
  | _ => cases x <;> rfl

end StreamController
