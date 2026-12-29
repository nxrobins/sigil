import StreamCursor.Projection
namespace StreamCursor
open StreamLine StreamBudget StreamController

variable {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes}
  {cs : List Pulse} {o : Observation}

/-- Read the cursor and register snapshot after exactly n accepted commands. -/
theorem every_cut (v : checked i = true) (word : b < 2^64) (raw : Representable p)
    (e source cs n) (room : n ≤ (session i e p b source cs).events.length) :
    let z := session i e p b source cs
    let es := z.events.take n
    ∃ prefixRun, certify i e p b source (cs.take n) prefixRun = true ∧
      prefixRun.record.report.log.events = es ∧
      z.marks[n]? = some ⟨(view es).received.length,(view es).written.length,
        visible prefixRun.record.report.result, prefixRun.record.report.log.left⟩ ∧
      SoundPrefix p es ∧ (view es).written <+: through source ∧
      (view es).received ++ prefixRun.memory.rest = source ∧
      prefixRun.record.report.log.left + paid prefixRun.record.report.log.calls = b := by
  let y := session i e p b source (cs.take n)
  let u := result (StreamBudget.bind i e p b) (start i e p b source (cs.take n))
  have go : StreamController.drive i e p b source (cs.take n) = some u := by
    simp [StreamController.drive,v,word,u]
  obtain ⟨unused,ev,_,snap⟩ := snapshot (invoke i e) p source (opened p b) {} cs n room
  obtain ⟨pc,_,rest,events,_⟩ := history raw go
  have equal : u.record.report.log.events = (session i e p b source cs).events.take n :=
    events.symm.trans ev
  have cert := certified.mpr ⟨go,rest.symm.trans unused⟩
  obtain ⟨read,write,_,_⟩ := offsets raw go
  obtain ⟨safe,_,pref,_⟩ := prefix_safe go List.prefix_rfl
  have conservation := (effects go).2.1.1
  refine ⟨u,cert,equal,?_,equal ▸ safe,equal ▸ pref,equal ▸ conservation,(Binding.resources go).2.2.1⟩
  change (session i e p b source cs).marks[n]? = some (mark y.handles y.pc) at snap
  rw [snap]
  change some (mark (session i e p b source (cs.take n)).handles
    (session i e p b source (cs.take n)).pc) = _
  unfold mark
  rw [read,write,pc,events,equal]

theorem no_effect (raw : Representable p) (no : ¬ Granted p) (i e b source cs) :
    session i e p b source cs = freeze (.normal (.stop .denied),b) {} cs := by
  have h := mt (gate_ok raw).mp no
  cases cs <;> simp [session,opened,h,execute,idle]

theorem after_cancel (g p xs n t b d cs) :
    let z := execute g p xs (.normal (.held n t true),b) d cs
    z.handles = d ∧ z.calls = [] ∧ z.pc.2 = b ∧
      (z.pc.1 = .normal (.held n t true) ∨ z.pc.1 = .normal (.stop .cancelled)) := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
  | cons c cs ih =>
    cases c with
    | delay k =>
      by_cases h : k = n
      · simp only [execute,dispatch,if_pos h,prepend,Ports.commit]
        exact ih
      simp [execute,dispatch,h,freeze]
    | reply k ok =>
      by_cases h : k = n
      · cases cs <;> simp [execute,dispatch,h,prepend,Ports.commit,settleAt,freeze]
      simp [execute,dispatch,h,freeze]
    | _ => simp [execute,dispatch,freeze]

theorem late (g p xs n b q) :
    send g p xs n b true q .read =
      some (.commit n (.read p.input p.capacity) (xs.take (min q p.capacity)),
        (.normal (.held n none true),b),[]) := rfl

end StreamCursor
