import KeyValue.Operations
import FileWrite.Realize

namespace KeyValue

variable {s : Slot} {v : Service} {xs : Bytes} {a : List Act}

theorem accumulated (c : Cell) (es : List FileWrite.Event) (done : Bytes) :
    applyCell {c with temporary := some done} (es.map Act.handle) =
    {c with temporary := some (done ++ FileWrite.writes es)} := by
  induction es generalizing done with
  | nil => simp [applyCell,FileWrite.writes]
  | cons e es ih =>
    change applyCell (update _ (.handle e)) _ = _
    cases e with
    | commit id bs =>
      rw [FileWrite.writes,← List.append_assoc]
      exact ih (done ++ bs)
    | _ => exact ih done

theorem input_fixed (i : Input) (es : List FileWrite.Event) :
    applyInput i (es.map Act.handle) = i := by
  induction es with
  | nil => rfl
  | cons e es ih => exact ih

theorem staging (c : Cell) (es : List FileWrite.Event) :
    applyCell c ([.openTemp,.truncate] ++ es.map Act.handle) =
      {c with temporary := some (FileWrite.writes es)} := by
  rw [cell_append]
  exact accumulated c es []

theorem checks (s v xs) : FileWrite.Checks (handle s) xs (stage s v xs) :=
  FileWrite.conforms ..

theorem delivered_all (h : (stage s v xs).status = .ok) :
    FileWrite.writes (stage s v xs).events = xs := by
  have sat := checks s v xs
  unfold FileWrite.Checks at sat
  rw [h] at sat
  exact FileWrite.success sat

theorem staged_prefix {es} (part : es <+: (stage s v xs).events) (c) :
    ∃ st, FileWrite.run (handle s) (FileWrite.next xs) es = some st ∧
      FileWrite.Account xs (FileWrite.writes es) st ∧ FileWrite.writes es <+: xs ∧
      applyCell c ([.openTemp,.truncate] ++ es.map Act.handle) =
        ⟨c.published,some (FileWrite.writes es)⟩ := by
  obtain ⟨u,check,acc,pre,full⟩ := FileWrite.cut (checks s v xs) part
  exact ⟨u,check,acc,pre.trans full,staging c es⟩

theorem put_ok : (put s v xs).code = 0 ↔
    v.openOK = true ∧ (stage s v xs).status = .ok ∧ v.renameOK = true := by
  dsimp only [put,ending]
  (repeat' split) <;> simp_all

theorem requires_put (h : v.openOK = true) (ok : FileWrite.Progressing v.turns)
    (rename : v.renameOK = true) : (put s v xs).code = 0 :=
  put_ok.mpr ⟨h,FileWrite.completes ok ..,rename⟩

theorem publish (ok : (put s v xs).code = 0) (c) :
    applyCell c (put s v xs).events = ⟨some xs,none⟩ := by
  obtain ⟨h,done,ren⟩ := put_ok.mp ok
  simp only [put,h,if_true,ending,done,ne_eq,not_true_eq_false,if_false,ren]
  rw [cell_append,staging,delivered_all done]
  rfl

theorem failed_transfer (h : v.openOK = true) (bad : (stage s v xs).status ≠ .ok) (c) :
    let bs := FileWrite.writes (stage s v xs).events
    (put s v xs).code = -500 ∧ bs <+: xs ∧ bs ≠ xs ∧
    applyCell c (put s v xs).events = ⟨c.published,some bs⟩ := by
  obtain ⟨pre,ne⟩ := FileWrite.failure (checks s v xs) bad
  simp only [put,h,if_true,ending,if_pos bad,List.append_nil]
  exact ⟨trivial,pre,ne,staging ..⟩

theorem failed_rename (h : v.openOK = true) (ok : (stage s v xs).status = .ok)
    (fail : v.renameOK = false) (c) :
    (put s v xs).code = -500 ∧
    applyCell c (put s v xs).events =
      ⟨c.published,if v.cleanupOK then none else some xs⟩ := by
  cases clean : v.cleanupOK <;>
    simp only [put,h,ending,ok,ne_eq,not_true_eq_false,fail,clean,if_true,if_false,
      Bool.false_eq_true] <;> rw [cell_append,staging,delivered_all ok] <;> exact ⟨trivial,rfl⟩

end KeyValue
