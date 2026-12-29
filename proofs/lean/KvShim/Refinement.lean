import KvShim.Storage
import KvShim.Delivery
import KvShim.Arguments

namespace KvShim
open KeyValue
open KvIdentity (Context choose which kind)

def selectedCall (i : Intent) (s : Slot) (m : Input) (v : Service) (cell : Cell) : Facts :=
  match i.op with
  | .put bs => stageFile i s bs v
  | .delete => removeFile i s v cell
  | .get => fromFile i s m v cell

def authorize (x : Context) (i : Intent) (m : Input) (v : Service) (db : Store) : Facts :=
  match choose x i with
  | none => {route := .denied (which i.op), intent := i}
  | some g =>
    let s : Slot := ⟨g.id,KvIdentity.stem (x.digest i.key)⟩
    selectedCall i s m v (db s)

/-- This calculation never calls the specification's gate, run,
    perform, put, read, delete or output. The consumed observations are
    immutable over one normal call. -/
def classify (x : Context) (c : Call) (v : Service) (db : Store) : Option Facts := do
  match ← parse c with
  | .stop r f => return reject r f
  | .ok i => return authorize x i c.input v db

theorem performed (i s m v cell) :
    let d := selectedCall i s m v cell
    d.route.method = which i.op ∧ summary d = some (granted i s (perform m s v cell i.op)) := by
  dsimp only [selectedCall,perform]
  cases h : i.op with
  | put bs =>
    refine ⟨?_,stage_eq i s bs v h⟩
    unfold stageFile stageResult
    dsimp only
    (repeat' split) <;> rfl
  | delete =>
    refine ⟨?_,remove_eq i s v cell h⟩
    unfold removeFile
    dsimp only
    (repeat' split) <;> rfl
  | get =>
    refine ⟨?_,read_eq i s m v cell h⟩
    simp only [fromFile]
    cases cell.published <;> try rfl
    cases v.readFailure <;> try rfl
    dsimp only [deliver]
    (repeat' split) <;> rfl

theorem refines (x c v db) :
    ∃ d, classify x c v db = some d ∧ d.route.method = kind c.method ∧
      summary d = some (run x.policy c v db) := by
  obtain ⟨p,ok,spec⟩ := parsed c
  cases p with
  | stop r f =>
    obtain ⟨early,matchesMethod,outcome⟩ := spec
    refine ⟨reject r f,by rw [classify,ok]; rfl,matchesMethod,?_⟩
    rw [run,gate,early]; exact outcome
  | ok i =>
    change decode c = .ok i at spec
    refine ⟨authorize x i c.input v db,by rw [classify,ok]; rfl,?_⟩
    have h := KvIdentity.agrees spec
    rw [← h,run,gate,spec]
    simp only [KvIdentity.selected,authorize]
    cases choose x i with
    | none =>
      cases i.op <;> exact ⟨rfl,rfl⟩
    | some g => exact performed i _ _ _ _

def facts (x c v db) := (classify x c v db).getD {route := .missingExports .get}

theorem total (x c v db) :
    let d := facts x c v db
    classify x c v db = some d ∧ d.route.method = kind c.method ∧
      summary d = some (run x.policy c v db) := by
  obtain ⟨d,eq,valid⟩ := refines x c v db
  unfold facts
  rw [eq]; exact ⟨rfl,valid⟩

end KvShim
