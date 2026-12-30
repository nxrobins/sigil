import KvShim.Events

namespace KvShim
open KeyValue

/-- A transfer failure short-circuits before rename. Only failed
    publication invokes remove_file, whose error is discarded. -/
def stageResult (i : Intent) (s : Slot) (bs : Bytes) (v : Service)
    (a : FileWrite.Answer) : Facts :=
  if !v.openOK then
    {route := .writeFailed, intent := i, slot := s, writes := [.openTemp]}
  else
    let es := Act.openTemp :: .truncate :: a.events.map Act.handle
    let r := if a.status ≠ .ok then Route.writeFailed
      else if v.renameOK then Route.stored else Route.renameFailed
    {route := r, intent := i, slot := s, writes := es, cleanupOK := v.cleanupOK, bytes := bs}

def stageFile (i s bs) (v : Service) :=
  stageResult i s bs v ((WriteShim.writeAll (handle s) bs v.turns).finish (handle s))

theorem stage_eq (i : Intent) (s xs v) (op : i.op = .put xs) :
    summary (stageFile i s xs v) = some (granted i s (KeyValue.put s v xs)) := by
  obtain ⟨label,key,k⟩ := i
  cases op
  unfold stageFile
  rw [← WriteShim.reassemble]
  unfold KeyValue.put stage
  generalize FileWrite.serve (handle s) xs v.turns = a
  obtain ⟨es,status⟩ := a
  obtain ⟨readFailure,res,opened,turns,moved,cleanup,deleted⟩ := v
  cases opened
  · rfl
  cases status <;> cases moved <;> cases cleanup <;>
    simp [summary,stageResult,sequence,put,selected,check,inputs,firstSteps,evaluate,
      effect,actions,reply,report,conclude,granted,count,ending]

def removeFile (i : Intent) (s : Slot) (v : Service) (c : Cell) : Facts :=
  {route := if !v.deleteOK then .removeFailed else if c.published.isSome then .deleted else .absent
   intent := i, slot := s}

theorem remove_eq (i : Intent) (s v c) (op : i.op = .delete) :
    summary (removeFile i s v c) = some (granted i s (delete v c)) := by
  obtain ⟨label,key,k⟩ := i
  cases op
  unfold removeFile delete
  cases v.deleteOK <;> cases c.published <;> rfl

end KvShim
