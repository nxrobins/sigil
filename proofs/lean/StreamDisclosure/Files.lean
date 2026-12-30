import StreamDisclosure.Decision
namespace StreamDisclosure.Files
open StreamCursor StreamLine StreamBudget StreamController

/-- The coordinator supplies two live object identities independently.
    The identity pair stands for device and file number in the Unix test. -/
abbrev ObjectId := Nat × Nat
structure Binding where
  input : ObjectId
  output : ObjectId
  deriving DecidableEq, Repr

/-- Private account of committed operations. A cancelled transfer can
    still commit. Each position is measured before the operation. -/
inductive Use where
  | start (input output : ObjectId)
  | read (target : ObjectId) (offset limit : Nat) (actual : Bytes)
  | write (target : ObjectId) (offset : Nat) (actual : Bytes)
  | close (target : ObjectId) (offset : Nat)
  deriving DecidableEq, Repr

def effect (f : Binding) (v : View) (op : Op) (bs : Bytes) : Use :=
  match op with
  | .start .. => .start f.input f.output
  | .read _ n => .read f.input v.received.length n bs
  | .write .. => .write f.output v.written.length bs
  | .close _ => if v.life = .both then .close f.input v.received.length
    else .close f.output v.written.length

def label (f : Binding) (v : View) : Event → Option (Nat × Use)
  | .commit k op bs => some (k,effect f v op bs)
  | _ => none

def records (f : Binding) (v : View) : List Event → List (Option (Nat × Use))
  | [] => []
  | x::xs => label f v x :: records f (note v x) xs

def matchesFiles (f : Binding) (es : List Event) (obs : List (Option (Nat × Use))) : Bool :=
  decide (f.input ≠ f.output ∧ obs = records f {} es)

theorem exact {f es obs} : matchesFiles f es obs = true ↔
    f.input ≠ f.output ∧ obs = records f {} es := by simp [matchesFiles]

theorem distinct {f : Binding} (h : f.input = f.output) (es obs) :
    matchesFiles f es obs = false := by simp [matchesFiles,h]

theorem reject_edit {f es obs} (yes : matchesFiles f es obs = true)
    {other} (bad : other ≠ obs) : matchesFiles f es other = false := by
  obtain ⟨_,rfl⟩ := exact.mp yes
  simp [matchesFiles,bad]

theorem at_index (f v pre x post) :
    (records f v (pre ++ x :: post))[pre.length]? =
      some (label f (pre.foldl note v) x) := by
  induction pre generalizing v with
  | nil => rfl
  | cons y ys ih => simp [records,ih]

theorem full {i : Image} {p : Policy} {b : Nat} (v : checked i = true)
    (rep : Representable p) (word : b < 2^64) (e xs cs) :
    let es := (session i e p b xs cs).events
    Secure p es ∧ Faithful {rest:=xs} es := by
  obtain ⟨o,run⟩ : ∃ o, StreamController.drive i e p b xs cs = some o := by
    simp [StreamController.drive,v,word]
  obtain ⟨_,_,_,events,_⟩ := history rep run
  dsimp only
  rw [events]
  exact ⟨(prefix_safe run List.prefix_rfl).1.1,(effects run).1⟩

theorem current {m : Memory} {pre x post}
    (faith : Faithful m (pre ++ x :: post)) :
    Physical (pre.foldl change m) x := by
  induction pre generalizing m with
  | nil => exact faith.1
  | cons y ys ih => exact ih faith.2

end StreamDisclosure.Files
