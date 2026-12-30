import StreamController.Online
open StreamLine StreamBudget
namespace StreamController.Incremental

variable {i j : Image} {e f : Engine} {p q : Policy} {b c : Nat}
    {es more : List Event} {r : Record}
theorem identity (first : Online.observe i e p b es = some r)
    (second : Online.observe j f q c more = some r) :
    i = j ∧ e = f ∧ p = q ∧ b = c ∧ es = more :=
  Stability.identity (Online.agrees.mp first) (Online.agrees.mp second)

theorem stopped (first : Online.observe i e p b es = some r)
    (low : r.report.result = .exhausted) (next : more ≠ []) :
    Online.observe i e p b (es ++ more) = none := by
  rw [Online.same] at first ⊢
  exact rejects_suffix first low next
theorem hidden (first : Online.observe i e p b es = some r)
    (low : r.report.result = .exhausted) :
    ∃ pre ticket channel capacity chunk,
    es = pre ++ [.commit ticket (.read channel capacity) chunk] ∧
    (view es).received = (view pre).received ++ chunk ∧
    (view es).written = (view pre).written ∧
    (r.report.log.calls.getLast?).bind (fun k => k.sample.answer) = none := by
  obtain ⟨a,n,id,cap,xs,eq,_,read,written,_,last⟩ :=
    stop (bound.mp (Online.agrees.mp first)).2 low
  exact ⟨a,n,id,cap,xs,eq,read,written,by simp [last]⟩

end StreamController.Incremental
