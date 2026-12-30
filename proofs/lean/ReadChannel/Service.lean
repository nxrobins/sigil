import ReadChannel.Contract
namespace ReadChannel
open CsvRead ReadProvider

/-- Construct a producer schedule with the input demand first.
    Retries are allowed. A short read leaves no EOF evidence. -/
def action (p : Pair) : IO.Progress → List Event
  | .retry n => [.read (p.reader,.ask n),.read (p.reader,.retry)]
  | .chunk n xs =>
    [.read (p.reader,.ask n),.send p.writer xs,.read (p.reader,.bytes xs)]

def waiting (xs : Bytes) : State := ⟨⟨.idle,xs,[]⟩,false⟩

def script (p : Pair) (plan : List IO.Progress) := plan.flatMap (action p)

def stop (p : Pair) (b : Bool) : List Event :=
  [.read (p.reader,.ask 1),.seal p.writer,
   .read (p.reader,if b then .bytes [] else .error),.read (p.reader,.release)]

theorem part (p xs) {x : IO.Progress} (good : x.good) :
    run p (waiting xs) (action p x) = some (waiting (xs ++ x.bytes)) := by
  cases x with
  | retry n =>
    simp [IO.Progress.good] at good
    simp [action,step,move,active,waiting,IO.step,IO.advance,guard,good,
      IO.Progress.bytes,run]
  | chunk n data =>
    cases data with
    | nil => simp [IO.Progress.good] at good
    | cons x ys =>
      simp [IO.Progress.good] at good
      have pos : 0 < n := by omega
      simp [action,run,step,move,active,canSend,waiting,IO.step,IO.advance,guard,good,
        pos,extend,IO.Progress.bytes]

theorem blocks (p xs) {plan : List IO.Progress} (good : ∀ x ∈ plan, IO.Progress.good x) :
    run p (waiting xs) (script p plan) = some (waiting (xs ++ IO.bytes plan)) := by
  induction plan generalizing xs with
  | nil => simp [script,run,IO.bytes]
  | cons x rest ih =>
    simp only [script,List.flatMap_cons,append,part p _ (good x (by simp)),Option.bind_some]
    simpa [script,IO.bytes] using ih (xs ++ x.bytes) (fun y mem => good y (by simp [mem]))

theorem edits (p xs changes) :
    run p (waiting xs) (List.map Event.edit changes) = some (waiting xs) := by
  induction changes with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,cons]
    exact ih

def schedule (p : Pair) (changes : List Edit) (plan : List IO.Progress) (ok : Bool) :=
  changes.map Event.edit ++ script p plan ++ stop p ok

theorem produced (p changes plan ok) : sent (schedule p changes plan ok) = IO.bytes plan := by
  have bytes : sent (script p plan) = IO.bytes plan := by
    induction plan with
    | nil => rfl
    | cons x xs ih => cases x <;>
        simp_all [sent,script,action,Event.sent,IO.bytes,IO.Progress.bytes]
  simp [sent] at bytes
  simp [sent,schedule,bytes,stop,Event.sent]

theorem done (p xs ok) : run p (waiting xs) (stop p ok) =
    some ⟨⟨.closed ok,xs,[]⟩,true⟩ := by
  cases ok <;> simp [stop,run,step,move,active,canSend,waiting,IO.step,IO.advance,guard]

theorem drains {plan : List IO.Progress} (good : ∀ x ∈ plan, IO.Progress.good x)
    (p changes ok) :
    run p initial (schedule p changes plan ok) =
      some ⟨⟨.closed ok,IO.bytes plan,[]⟩,true⟩ := by
  change run p (waiting []) _ = _
  rw [schedule,append,append,edits,Option.bind_some,blocks p _ good,
    List.nil_append,Option.bind_some,done]

end ReadChannel
