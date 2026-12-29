import StreamCursor.Ports
import StreamCursor.Words

namespace StreamCursor
open StreamLine StreamController StreamBudget

/-- Reuse the protocol's task and ticket types as register values.
    A cancelled held task has no executable successor. -/
abbrev Reg := Result × Nat
abbrev Action := Event × Reg × List Call

def gate (p : Policy) : Prop :=
  p.input ≠ 0 ∧ p.output ≠ 0 ∧ p.input ≠ p.output ∧
  p.input = p.readGrant.getD 0 ∧ p.output = p.writeGrant.getD 0 ∧
  1 ≤ p.capacity ∧ p.capacity ≤ 4096

instance (p : Policy) : Decidable (gate p) := by unfold gate;infer_instance

def Representable (p : Policy) := p.readGrant ≠ some 0 ∧ p.writeGrant ≠ some 0

theorem gate_ok {p : Policy} (a : Representable p) : gate p ↔ Granted p := by
  have h := Words.granted p.input p.output (p.readGrant.getD 0) (p.writeGrant.getD 0) p.capacity
  rw [Words.restore a.1,Words.restore a.2] at h
  exact h.symm

def opened (p : Policy) (b : Nat) : Reg :=
  if gate p then (.normal (.ready 0 .start), b) else (.normal (.stop .denied), b)

def token (p : Policy) : Task → Op
  | .start => .start p.input p.output
  | .read => .read p.input p.capacity
  | .write buf _ => .write p.output buf
  | .closeIn => .close p.input
  | .closeOut => .close p.output

theorem token_eq (p t) : token p t = request p t := by cases t <;> rfl

def holder (n : Nat) (cancel : Bool) (t : Option Task) : State :=
  .held n (if cancel then none else t) cancel

def settleAt (k : Nat) (cancel ok : Bool) (t : Option Task) : State :=
  if cancel then .stop .cancelled else if !ok then .stop (.failed k)
  else match t with
    | none => .stop .ok
    | some next => .ready (k+1) next

def advanceWrite (buf : Bytes) (found : Bool) (count : Nat) : Task :=
  if count < buf.length then .write (buf.drop count) found
  else if found then .closeIn else .read

/-- The input cursor determines the actual bytes. A paid guest response
    drives dispatch. Settlement after cancellation skips the guest. -/
def send (g : Guest) (p : Policy) (rest : Bytes) (n b : Nat)
    (cancel : Bool) (limit : Nat) (task : Task) : Option Action :=
  let done (xs : Bytes) (t : Option Task) : Option Action :=
    some (.commit n (token p task) xs,(.normal (holder n cancel t),b),[])
  match task with
  | .start => done [] (some .read)
  | .read => do
    let xs := rest.take (min limit p.capacity)
    if cancel then done xs none else
      let z ← g xs b
      let s := match z.answer with
        | none => Result.exhausted
        | some ans => .normal (.held n (if ans.isEmpty then some .closeIn
            else some (.write ans (ans.contains 10))) false)
      return (.commit n (.read p.input p.capacity) xs,(s,b-z.paid),[⟨n,b,xs,z⟩])
  | .write buf found =>
    let part := buf.take (min limit buf.length)
    if part.isEmpty then none else done part (some (advanceWrite buf found part.length))
  | .closeIn => done [] (some .closeOut)
  | .closeOut => done [] none

/-- Failure to dispatch leaves the current instruction unconsumed.
    Each successful dispatch records one event, including a failed reply. -/
def dispatch (g : Guest) (p : Policy) (rest : Bytes) (r : Reg)
    (c : Pulse) : Option Action :=
  let b := r.2
  let emit (x : Event) (s : State) : Option Action := some (x,(.normal s,b),[])
  match r.1,c with
  | .normal (.ready n t), .issue k =>
    if k = n ∧ gate p then emit (.ask k (token p t)) (.pending n t false) else none
  | .normal (.ready ..), .cancel => emit .cancel (.stop .cancelled)
  | .normal (.pending n t false), .cancel => emit .cancel (.pending n t true)
  | .normal (.held n _ false), .cancel => emit .cancel (.held n none true)
  | .normal s@(.pending n ..), .delay k
  | .normal s@(.held n ..), .delay k =>
    if k = n then emit (.delay k) s else none
  | .normal (.pending n t flag), .transfer k q =>
    if k = n ∧ q ≠ 0 ∧ gate p then send g p rest n b flag q t else none
  | .normal (.pending n _ flag), .reply k false =>
    if k = n then emit (.reply k false) (settleAt n flag false none) else none
  | .normal (.held n task flag), .reply k ok =>
    if k = n then emit (.reply k ok) (settleAt n flag ok task) else none
  | _,_ => none

end StreamCursor
