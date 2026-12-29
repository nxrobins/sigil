import StreamDisclosure.Tail

namespace StreamDisclosure.Unread
open StreamCursor StreamLine StreamController StreamBudget
variable {p : Policy} {i : Image} {b : Nat}

theorem received (v : checked i = true) (word : b < 2^64) (rep : Representable p)
    (e xs cs) :
    let z := session i e p b xs cs
    xs.take z.handles.rd = (view z.events).received := by
  obtain ⟨o,run⟩ : ∃ o, StreamController.drive i e p b xs cs = some o := by
    simp [StreamController.drive,v,word]
  exact (offsets rep run).2.2.1

/-- Only the committed payload, including read-ahead, can distinguish the two
    sessions. The raw claim itself also contains the complete private source. -/
theorem session_iff (v : checked i = true) (word : b < 2^64) (rep : Representable p)
    (e xs ys cs) :
    session i e p b xs cs = session i e p b ys cs ↔
    xs.take (session i e p b xs cs).handles.rd = ys.take (session i e p b ys cs).handles.rd := by
  constructor
  · intro eq
    rw [received v word rep e xs cs,received v word rep e ys cs,eq]
  intro same
  rcases Nat.le_total ys.length xs.length with le|le
  · exact equal_read v le same
  exact (equal_read v le same.symm).symm

theorem denied (rep : Representable p) (no : ¬ Granted p) (i e b xs ys cs) :
    session i e p b xs cs = session i e p b ys cs := by
  rw [no_effect rep no,no_effect rep no]

theorem before_eof (v : checked i = true) (e p b xs ys cs)
    (more : (session i e p b xs cs).handles.rd < xs.length)
    (same : xs.take (session i e p b xs cs).handles.rd = ys.take (session i e p b xs cs).handles.rd) :
    session i e p b xs cs = session i e p b ys cs :=
  stable v e p _ _ cs more same (Nat.le_refl _)

end StreamDisclosure.Unread
