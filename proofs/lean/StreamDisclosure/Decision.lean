import StreamDisclosure.Report
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

variable {a : Review} {i : Image} {p : Policy} {b : Nat} {e : Engine}
  {xs ys : Bytes} {cs : List Pulse} {row : List Nat} {z : Report}

theorem eligible (got : fresh a i e row = some z) :
    permitted a ∧ checked i = true ∧
    ∃ p b xs cs, Words.parse row = some (p,b,xs,cs) ∧ Granted p ∧ b < 2^64 ∧
      z = report a (erase (session i e p b xs cs)) := by
  cases h : Words.parse row with
  | none => simp [fresh,h] at got
  | some t =>
    rcases t with ⟨q,c,source,pulses⟩
    simp [fresh,h,inspect] at got
    have ⟨⟨ok,v,g,word⟩,eq⟩ := got
    exact ⟨ok,v,q,c,source,pulses,rfl,(gate_ok (decoded h).1).mp g,word,eq.symm⟩

theorem exact_answer (got : fresh a i e row = some z) :
    ∃ witness, capture i e row = some witness ∧ z.answer = output i e row witness := by
  obtain ⟨_,v,q,c,source,pulses,h,_,_,rfl⟩ := eligible got
  have make : capture i e row =
      some ⟨StreamBudget.bind i e q c,row,session i e q c source pulses⟩ :=
    StreamCursor.selected.mpr ⟨v,q,c,source,pulses,h,rfl⟩
  refine ⟨_,make,?_⟩
  simp [report,answerOf,erase,output,verifyClaim,make]

theorem successful (got : fresh a i e row = some z) (ok : z.answer = some ys) :
    permitted a ∧ checked i = true ∧
    ∃ p b xs cs, Words.parse row = some (p,b,xs,cs) ∧ Granted p ∧
      (session i e p b xs cs).unused = [] ∧ ys = through xs ∧
      ys = (view (session i e p b xs cs).events).written ∧
      (10 ∉ ys → (session i e p b xs cs).handles.rd = xs.length) := by
  obtain ⟨allow,v,q,c,source,pulses,h,g,word,rfl⟩ := eligible got
  have ⟨done,out⟩ :=
    (show ((session i e q c source pulses).unused = [] ∧
      (session i e q c source pulses).pc.1 = .normal (.stop .ok)) ∧
      (session i e q c source pulses).handles.output = ys by simpa [report,answerOf,erase] using ok)
  obtain ⟨o,run⟩ : ∃ o, StreamController.drive i e q c source pulses = some o := by
    simp [StreamController.drive,v,word]
  obtain ⟨_,line,written,empty,_⟩ := success (decoded h).1 run done.2
  subst ys
  exact ⟨allow,v,q,c,source,pulses,h,g,done.1,line,written,empty⟩

theorem incomplete (parsed : Words.parse row = some (p,b,xs,cs))
    (left : (session i e p b xs cs).unused ≠ []) (a) :
    (fresh a i e row).bind Report.answer = none := by
  simp [fresh,parsed,inspect]
  rintro _ _ _ _ _ rfl
  simp [report,answerOf,erase,left]

theorem must_publish (allow : permitted a) (v : checked i = true)
    (parsed : Words.parse row = some (p,b,xs,cs)) (g : Granted p)
    (done : (session i e p b xs cs).pc.1 = .normal (.stop .ok))
    (all : (session i e p b xs cs).unused = []) :
    (fresh a i e row).bind Report.answer = some (through xs) := by
  have ⟨raw,word,_⟩ := decoded parsed
  obtain ⟨o,run⟩ : ∃ o, StreamController.drive i e p b xs cs = some o := by
    simp [StreamController.drive,v,word]
  have out := (success raw run done).2.1
  simp [fresh,parsed,inspect,allow,v,(gate_ok raw).mpr g,word,report,answerOf,erase,all,done,out]

end StreamDisclosure
