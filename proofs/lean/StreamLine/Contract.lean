import StreamLine.Machine

namespace StreamLine

inductive Life where
  | fresh | both | output | closed
deriving DecidableEq, Repr

/-- History projection, independently of the checker's task and reply state.
    Neither a proposal nor a reply adds any bytes to the transfer totals. -/
structure View where
  life : Life := .fresh
  received : Bytes := []
  written : Bytes := []
  lastRead : Option (Nat × Bytes) := none
deriving DecidableEq, Repr

def record (v : View) (op : Op) (xs : Bytes) : View :=
  match op with
  | .start .. => {v with life := .both}
  | .read _ cap => {v with received := v.received ++ xs, lastRead := some (cap,xs)}
  | .write .. => {v with written := v.written ++ xs}
  | .close _ => {v with life := if v.life = .both then .output else .closed}

def note (v : View) : Event → View
  | .commit _ op xs => record v op xs
  | _ => v

def view (es : List Event) : View := es.foldl note {}

theorem view_snoc (es e) : view (es ++ [e]) = note (view es) e := by
  simp [view]

def EndRead (v : View) : Prop := ∃ n, n > 0 ∧ v.lastRead = some (n,[])

def Complete (v : View) : Prop :=
  v.written = through v.received ∧ (10 ∉ v.written → EndRead v)

def Success (es : List Event) : Prop :=
  (view es).life = .closed ∧ Complete (view es)

/-- Checked at issue, even if the call never returns, and again at commit. -/
def Permitted (p : Policy) (v : View) (op : Op) : Prop :=
  Granted p ∧ match op with
  | .start i o => v.life = .fresh ∧ p.readGrant = some i ∧ p.writeGrant = some o ∧ i ≠ o
  | .read i n => v.life = .both ∧ p.readGrant = some i ∧ n = p.capacity ∧ 0 < n ∧
      10 ∉ v.received ∧ ¬ EndRead v ∧ v.written = v.received
  | .write o buf => v.life = .both ∧ p.writeGrant = some o ∧ buf ≠ [] ∧
      buf.length ≤ p.capacity ∧ v.written ++ buf = through v.received
  | .close i => Complete v ∧ ((v.life = .both ∧ p.readGrant = some i) ∨
      (v.life = .output ∧ p.writeGrant = some i))

def Transfer (op : Op) (xs : Bytes) : Prop :=
  match op with
  | .read _ n => xs.length ≤ n
  | .write _ offer => xs ≠ [] ∧ xs <+: offer
  | _ => xs = []

def SafeEvent (p : Policy) (v : View) : Event → Prop
  | .ask _ op => Permitted p v op
  | .commit _ op xs => Permitted p v op ∧ Transfer op xs
  | _ => True

/-- Explicit evidence that a reply has a matching pending request.
    The ticket does not advance until the first matching reply. -/
inductive Cursor where
  | idle (n : Nat)
  | asked (n : Nat) (op : Op)
  | posted (n : Nat)
deriving DecidableEq, Repr

def move (c : Cursor) : Event → Cursor
  | .ask n op => .asked n op
  | .commit n .. => .posted n
  | .reply n _ => .idle (n + 1)
  | _ => c

def cursor (es : List Event) := es.foldl move (.idle 0)

def Ordered (c : Cursor) (e : Event) : Prop :=
  match c,e with
  | _, .cancel => True
  | .idle n, .ask k _ => k = n
  | .asked n _, .delay k | .posted n, .delay k => k = n
  | .asked n op, .commit k act _ => k = n ∧ act = op
  | .asked n _, .reply k false | .posted n, .reply k _ => k = n
  | _, _ => False

def Secure (p : Policy) (es : List Event) : Prop :=
  ∀ a e b, es = a ++ e :: b → SafeEvent p (view a) e ∧ Ordered (cursor a) e

def SoundPrefix (p : Policy) (es : List Event) : Prop :=
  Secure p es ∧ (view es).written <+: through (view es).received

end StreamLine
