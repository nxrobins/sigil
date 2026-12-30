import StreamCursor.Claim
namespace StreamCursor
open StreamLine StreamBudget StreamController

def captureMark (m : Mark) :=
  [m.rd,m.wr,m.pc.2] ++ StreamController.Controls.status m.pc.1

def report (z : Session) : Receipt :=
  ⟨⟨z.events,z.calls,z.pc.2,decide (z.pc.1 = .exhausted)⟩,z.pc.1⟩

def row (index : Nat) (xs : Bytes) (z : Session) :=
  StreamBudget.Controls.row index (report z) ++ StreamController.Controls.status z.pc.1 ++
    [z.unused.length] ++ StreamLine.Controls.bytes (xs.drop z.handles.rd) ++
    StreamLine.Controls.bytes z.handles.output

def instrumented (index : Nat) (xs : Bytes) (z : Session) :=
  row index xs z ++ [z.marks.length] ++ z.marks.flatMap captureMark

theorem erase_tag (r : Result) :
    StreamBudget.Controls.tag (visible r) = StreamBudget.Controls.tag r ∧
    StreamController.Controls.status (visible r) = StreamController.Controls.status r := by
  unfold visible
  split <;> exact ⟨rfl,rfl⟩

theorem same_row {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes}
    {cs : List Pulse} {o : Observation} (raw : Representable p)
    (run : StreamController.drive i e p b source cs = some o) (index) :
    row index source (session i e p b source cs) = StreamController.Controls.row index o := by
  obtain ⟨pc,_,rest,ev,gs⟩ := history raw run
  have mem := (agrees raw run).2
  have unread := congrArg Memory.rest mem
  have written := congrArg Memory.sink mem
  simp only [Ports.memory] at unread written
  have tags := erase_tag o.record.report.result
  simp only [row,report,StreamController.Controls.row,StreamBudget.Controls.row,
    pc,rest,ev,gs,unread,written,tags.1,tags.2]

theorem mark_count (i e p b source cs) :
    let z := session i e p b source cs
    (z.marks.flatMap captureMark).length = 5 * (z.events.length + 1) := by
  have size (m : Mark) : (captureMark m).length = 5 := by
    unfold captureMark StreamController.Controls.status
    split <;> rfl
  have many (ms : List Mark) : (ms.flatMap captureMark).length = 5 * ms.length := by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [List.flatMap_cons,List.length_append,size,ih,List.length_cons]; omega
  simp only [many,session,(count _ _ _ _ _ _).1]

end StreamCursor
