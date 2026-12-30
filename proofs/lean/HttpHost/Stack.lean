import HttpHost.Image

namespace HttpHost
open KeyValue (Input)
open FileWrite (Frame)

def applyStep (f : Frame) : Step → Option Frame
  | .two => some {f with stack := .narrow 2 :: f.stack}
  | .url => some {f with stack := .narrow 22 :: f.stack}
  | .header => some {f with stack := .narrow 24 :: f.stack}
  | .op i => FileWrite.op f i

def execute (f : Frame) : List Step → Option Frame
  | [] => some f
  | x :: xs => (applyStep f x).bind (execute · xs)

def arguments (k : Kind) (i : Input) (ptr len : Int32) : Option (Call × Frame) := do
  let f ← execute (FileWrite.initialFrame ptr len) (args k)
  let after := {f with stack := []}
  match k,f.stack with
  | .get,[.narrow n,.narrow url] => return (⟨i,⟨url,n⟩,.get⟩,after)
  | .post,[.narrow b,.narrow body,.narrow n,.narrow url] =>
    return (⟨i,⟨url,n⟩,.post ⟨body,b⟩⟩,after)
  | .hdrs,[.narrow h,.narrow x,.narrow b,.narrow y,.narrow n,.narrow u] =>
    return (⟨i,⟨u,n⟩,.fields ⟨y,b⟩ ⟨x,h⟩ false⟩,after)
  | .secret,[.narrow h,.narrow x,.narrow b,.narrow y,.narrow n,.narrow u] =>
    return (⟨i,⟨u,n⟩,.fields ⟨y,b⟩ ⟨x,h⟩ true⟩,after)
  | _,_ => none

def call (k : Kind) (i : Input) (ptr n : Int32) : Call :=
  match k with
  | .get => ⟨i,⟨ptr,n⟩,.get⟩
  | .post => ⟨i,⟨ptr,22⟩,.post ⟨ptr+22,n-22⟩⟩
  | .hdrs | .secret => ⟨i,⟨ptr,22⟩,.fields ⟨ptr+22,2⟩ ⟨ptr+24,n-24⟩ (k == .secret)⟩

theorem stack (k i ptr n) :
    ∃ f, arguments k i ptr n = some (call k i ptr n,f) ∧
      ∀ v, FileWrite.returned f v = some v := by
  cases k <;> exact ⟨_,rfl,fun _ => rfl⟩

def invoke (raw : Image) (k : Kind) (i : Input) (ptr n : Int32)
    (p : Parser) (g : Policy) (v : Peer) (s : Schedule) (r : KeyValue.Resource) : Option Receipt := do
  if raw ≠ template k then none else
  let (c,f) ← arguments k i ptr n
  let out := serve p g c v s r
  let value ← FileWrite.returned f out.visible.code
  return {out with visible := {out.visible with code := value}}

theorem exact_result {t} (ok : check t = true) (k i ptr n p g v s r) :
    invoke (t.image k) k i ptr n p g v s r = some (serve p g (call k i ptr n) v s r) := by
  have h : t = standard := of_decide_eq_true ok
  have eq : t.image k = template k := by cases k <;> rw [h] <;> rfl
  obtain ⟨f,ha,hr⟩ := stack k i ptr n
  simp [invoke,eq,ha,hr]

theorem mismatched {raw k} (ne : raw ≠ template k) (i ptr n p g v s r) :
    invoke raw k i ptr n p g v s r = none := by simp [invoke,ne]

end HttpHost
