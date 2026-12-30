import HttpBody.Recover
import HttpBody.Listing

namespace HttpBody
open HttpHost HttpWatch HttpExchange
open KeyValue (Bytes valueCap)

def selected : Task → Option Op
  | .body b => some (.start b)
  | .post (.done a) => some (.post a)
  | .dropGuard => some .release
  | _ => none

def phase (w : Work) := w.read.toList.map Op.start ++ w.done.toList.map Op.post

theorem schedule (p g v n i q) :
    (tasks p g v n i q).filterMap selected = phase (run p g v n i q) := by
  induction n generalizing i q with
  | zero => rfl
  | succ n ih =>
    rw [tasks,run]
    cases step p g q (v i q) with
    | follow r => exact ih (i+1) r
    | body b => cases h : finish b <;> simp [phase,h,selected,finishTasks]
    | _ => rfl

def extra (ps : List Pull) : Option Op → List Tick
  | some (.start _) => ps.map Tick.pull
  | _ => []

def decorate (ps : List Pull) (xs : List Action) :=
  xs.flatMap fun a => Tick.outer a :: extra ps (observe (.outer a))

def expand (ps : List Pull) : Op → List Op
  | .start b => .start b :: ps.map Op.input
  | x => [x]

theorem erased_pulls (ps xs) : (decorate ps xs).filterMap project = xs := by
  have erased : (ps.map Tick.pull).filterMap project = [] := by
    induction ps <;> simp_all [project]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold decorate at *
    rw [List.flatMap_cons,List.filterMap_append,ih]
    unfold extra
    split <;> simp [project,erased]

theorem mapped (ps xs) :
    (decorate ps xs).filterMap observe =
      (xs.filterMap fun a => observe (.outer a)).flatMap (expand ps) := by
  have mappedPs : (ps.map Tick.pull).filterMap observe = ps.map Op.input := by
    induction ps <;> simp_all [observe]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold decorate at *
    rw [List.flatMap_cons,List.filterMap_append,ih]
    cases h : observe (.outer x) with
    | none => simp [h,extra]
    | some op => cases op <;> simp [h,extra,expand,mappedPs]

def task : Event → Option Op
  | .worker t _ => selected t
  | _ => none

theorem events (j fmt n es) :
    (full j fmt n es).filterMap (fun a => observe (.outer a)) = es.filterMap task := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih =>
    have same : observe (.outer (.signal e)) = task e := by
      cases e with
      | worker t _ =>
        cases t with
        | post m => cases m <;> rfl
        | _ => rfl
      | _ => rfl
    rw [full,List.filterMap_append,ih,liftOne]
    cases report e with
    | none => simp only [List.filterMap_cons,same]; cases task e <;> rfl
    | some q =>
      by_cases h : fmt n q = [] <;> simp only [h,if_true,if_false,List.filterMap_cons,same] <;> cases task e <;> rfl

theorem observed_work (j : Job) : (timelyEvents j).filterMap task = phase j.work := by
  have callerOnly : ∀ ms, (List.map caller ms).filterMap task = [] := by
    intro ms; induction ms <;> simp_all [caller,task]
  have workerOnly : ∀ ts, (List.map beforeReturn ts).filterMap task = List.filterMap selected ts := by
    intro ts; rw [List.filterMap_map]; rfl
  rw [timelyEvents,List.filterMap_append,List.filterMap_append,List.filterMap_append,
    callerOnly,workerOnly]
  simpa [task,Job.actions,Job.work] using schedule j.parser j.grants j.peer 6 0 j.initial

theorem constructive {j : Job} {bs ps} (fmt : Format)
    (service : j.work.read = some ⟨bs,.eof⟩)
    (complete : j.work.done = some (.pass bs))
    (small : bs.length ≤ valueCap)
    (valid : Recover.recover valueCap [] ps = some ⟨bs,.eof⟩) :
    trace (decorate ps (full j fmt 0 (timelyEvents j))) = some (.closed ⟨bs,.eof⟩) := by
  rw [trace,mapped,events,observed_work]
  have h := (Recover.independent (cap:=valueCap) (ps:=ps) (b:=⟨bs,.eof⟩) (a:=some (.pass bs))).mpr
    ⟨valid,.inr (.inl ⟨rfl,small,rfl⟩)⟩
  simpa [phase,service,complete,expand,Recover.finalOp] using h

theorem possible {bs : Bytes} (fits : bs.length ≤ valueCap) :
    ∃ ps, Recover.recover valueCap [] ps = some ⟨bs,.eof⟩ := by
  cases bs with
  | nil => exact ⟨[.zero 1],by decide⟩
  | cons x xs =>
    refine ⟨[.data (xs.length+1) (x::xs),.zero 1],?_⟩
    simp [Recover.recover] at *
    grind

end HttpBody
