import KeyValue.Image

namespace KeyValue
open FileWrite (Frame)

def applyStep (f : Frame) : Step → Option Frame
  | .two => some {f with stack := .narrow 2 :: f.stack}
  | .four => some {f with stack := .narrow 4 :: f.stack}
  | .op i => FileWrite.op f i

def execute (f : Frame) : List Step → Option Frame
  | [] => some f
  | x :: xs => (applyStep f x).bind (execute · xs)

def arguments (k : Kind) (i : Input) (ptr len : Int32) : Option (Call × Frame) := do
  let f ← execute (FileWrite.initialFrame ptr len) (args k)
  let after := {f with stack := []}
  match k,f.stack with
  | .put,[.narrow v,.narrow x,.narrow n,.narrow key,.narrow m,.narrow ns] =>
    return (⟨i,⟨ns,m⟩,⟨key,n⟩,.put ⟨x,v⟩⟩,after)
  | .get,[.narrow n,.narrow key,.narrow m,.narrow ns] =>
    return (⟨i,⟨ns,m⟩,⟨key,n⟩,.get⟩,after)
  | .delete,[.narrow n,.narrow key,.narrow m,.narrow ns] =>
    return (⟨i,⟨ns,m⟩,⟨key,n⟩,.delete⟩,after)
  | _,_ => none

def call (k : Kind) (i : Input) (ptr n : Int32) : Call :=
  match k with
  | .put => ⟨i,⟨ptr,2⟩,⟨ptr+2,2⟩,.put ⟨ptr+4,n-4⟩⟩
  | .get => ⟨i,⟨ptr,2⟩,⟨ptr+2,n-2⟩,.get⟩
  | .delete => ⟨i,⟨ptr,2⟩,⟨ptr+2,n-2⟩,.delete⟩

theorem stack (k i ptr n) :
    ∃ f, arguments k i ptr n = some (call k i ptr n,f) ∧
      ∀ v, FileWrite.returned f v = some v := by
  cases k <;> exact ⟨_,rfl,fun _ => rfl⟩

def invoke (raw : Image) (k : Kind) (i : Input) (ptr n : Int32)
    (p : Policy) (v : Service) (db : Store) : Option Receipt := do
  if raw ≠ template k then none else
  let (c,f) ← arguments k i ptr n
  let r := run p c v db
  let value ← FileWrite.returned f r.code
  return ⟨r.journal,value⟩

theorem exact_result {t} (ok : check t = true) (k i ptr n p v db) :
    invoke (t.image k) k i ptr n p v db = some (run p (call k i ptr n) v db) := by
  have h : t = standard := of_decide_eq_true ok
  have eq : t.image k = template k := by cases k <;> rw [h] <;> rfl
  obtain ⟨f,ha,hr⟩ := stack k i ptr n
  simp [invoke,eq,ha,hr]

theorem mismatched {raw k} (ne : raw ≠ template k) (i ptr n p v db) :
    invoke raw k i ptr n p v db = none := by simp [invoke,ne]

end KeyValue
