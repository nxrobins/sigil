import StreamDisclosure.Monitor
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

def compact : Review := ⟨some true,some true,none⟩
def detailed : Review := ⟨some true,some true,some true⟩

theorem width (m) : (point m).length = 4 := by
  unfold point StreamController.Controls.status
  split <;> rfl

theorem stride (ms : List (Nat × Reg)) :
    (ms.map point).flatten.length = ms.length * 4 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,width,ih,List.length_cons];omega

theorem no_report (a i e row) :
    pack (fresh a i e row) = [0] ↔ fresh a i e row = none := by
  cases fresh a i e row with
  | none => exact iff_of_true rfl rfl
  | some out => cases out with
    | mk ans detail => cases detail <;> simp [pack]

theorem compact_wire {i e row z} (got : fresh compact i e row = some z) :
    pack (fresh compact i e row) =
    match z.answer with
    | some ys => [1,1,ys.length] ++ ys.map UInt8.toNat
    | none => [1,0,0] := by
  rw [got]
  have quiet := no_progress (by decide : compact.progress ≠ some true) got
  cases h : z.answer <;> simp [pack,quiet,h,StreamLine.Controls.bytes]

theorem journal {i e row z} (got : fresh detailed i e row = some z) :
    ∃ p b xs cs, Words.parse row = some (p,b,xs,cs) ∧ Granted p ∧
      let t := session i e p b xs cs
      ∃ ms, z.detail = some (t.unused.length,ms) ∧
        ms.length = t.events.length+1 ∧
        ms.flatten.length = (t.events.length+1)*4 ∧
        ∀ n, n ≤ t.events.length →
          let w := session i e p b xs (cs.take n)
          ms[n]? = some (point (w.handles.wr,w.pc)) ∧
            w.handles.output <+: through xs ∧ w.pc.2 + paid w.calls = b := by
  obtain ⟨_,v,p,b,xs,cs,parsed,g,word,rfl⟩ := eligible got
  let t := session i e p b xs cs
  let pts := (erase t).points
  have count : pts.length = t.events.length+1 := by
    simp only [pts,erase,List.length_map]
    exact (StreamCursor.count (invoke i e) p xs (opened p b) {} cs).1
  refine ⟨p,b,xs,cs,parsed,g,pts.map point,rfl,by rw [List.length_map,count],
    by rw [stride,count],?_⟩
  intro n room
  obtain ⟨_,_,_,mark⟩ := snapshot (invoke i e) p xs (opened p b) {} cs n room
  obtain ⟨o,run⟩ : ∃ o, StreamController.drive i e p b xs (cs.take n) = some o := by
    simp [StreamController.drive,v,word]
  have ⟨part,cost,_⟩ := retained (decoded parsed).1 run
  refine ⟨?_,part,cost⟩
  simp only [pts,erase,List.getElem?_map,t,StreamCursor.session,mark,Option.map_some]
  rfl

end StreamDisclosure
