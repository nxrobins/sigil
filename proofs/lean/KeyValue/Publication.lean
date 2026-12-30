import KeyValue.Staging
import FileWrite.Journal

namespace KeyValue

variable {s : Slot} {v : Service} {xs : Bytes} {a : List Act}

def SafePut (c d : Cell) (i j : Input) (xs : Bytes) (code : Int) : Prop :=
  j = i ∧
    ((d.published = c.published ∧
       (d.temporary = c.temporary ∨ d.temporary = none ∨
         ∃ part, d.temporary = some part ∧ part <+: xs)) ∨
     (d = ⟨some xs,none⟩ ∧ code = 0))

theorem two_steps {x y : Act} (p : a <+: [x,y]) :
    a = [] ∨ a = [x] ∨ a = [x,y] := by
  simp [List.prefix_cons_iff] at p
  rcases p with h | ⟨b,rfl,h | h⟩ <;> simp_all

theorem three_steps {x y z : Act} (p : a <+: [x,y,z]) :
    a = [] ∨ a = [x] ∨ a = [x,y] ∨ a = [x,y,z] := by
  rw [List.prefix_cons_iff] at p
  rcases p with h | ⟨b,rfl,h⟩
  · exact .inl h
  · rcases two_steps h with rfl | rfl | rfl <;> simp

theorem pre_open {a : List Act} (p : a <+: [.openTemp,.truncate]) (c i xs code) :
    SafePut c (applyCell c a) i (applyInput i a) xs code := by
  rcases two_steps p with rfl | rfl | rfl
  · exact ⟨rfl,.inl ⟨rfl,.inl rfl⟩⟩
  · exact ⟨rfl,.inl ⟨rfl,.inl rfl⟩⟩
  · exact ⟨rfl,.inl ⟨rfl,.inr (.inr ⟨[],rfl,List.nil_prefix⟩)⟩⟩

theorem while_staging (p : a <+: [.openTemp,.truncate] ++
    (stage s v xs).events.map Act.handle) (c i code) :
    SafePut c (applyCell c a) i (applyInput i a) xs code := by
  rcases FileWrite.prefix_split p with early | ⟨b,rfl,h⟩
  · exact pre_open early c i xs code
  obtain ⟨es,rfl,part⟩ := FileWrite.map_cut h
  obtain ⟨_,_,_,pre,eq⟩ := staged_prefix part c
  rw [input_append,input_fixed]
  exact ⟨rfl,.inl ⟨by rw [eq],.inr (.inr ⟨_,by rw [eq],pre⟩)⟩⟩

theorem finishing (h : a <+: (ending v (stage s v xs)).events) (c i) :
    let since := FileWrite.writes (stage s v xs).events
    SafePut c (applyCell ⟨c.published,some since⟩ a) i (applyInput i a)
      xs (ending v (stage s v xs)).code := by
  have pre := FileWrite.retained (FileWrite.accounted (checks s v xs))
  unfold ending at *
  split at h
  · rename_i ne
    rw [if_pos ne]
    simp at h
    subst a
    exact ⟨rfl,.inl ⟨rfl,.inr (.inr ⟨_,rfl,pre⟩)⟩⟩
  · rename_i good
    rw [if_neg good,delivered_all (Classical.byContradiction good)]
    split at h
    · rename_i ok
      rw [if_pos ok]
      rcases two_steps h with rfl | rfl | rfl
      · exact ⟨rfl,.inl ⟨rfl,.inr (.inr ⟨_,rfl,List.prefix_refl _⟩)⟩⟩
      · exact ⟨rfl,.inl ⟨rfl,.inr (.inr ⟨_,rfl,List.prefix_refl _⟩)⟩⟩
      · exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
    · rename_i bad
      rw [if_neg bad]
      split at h
      · rcases three_steps h with rfl | rfl | rfl | rfl
        all_goals first
          | exact ⟨rfl,.inl ⟨rfl,.inr (.inr ⟨_,rfl,List.prefix_refl _⟩)⟩⟩
          | exact ⟨rfl,.inl ⟨rfl,.inr (.inl rfl)⟩⟩
      · rcases two_steps h with rfl | rfl | rfl
        all_goals exact ⟨rfl,.inl ⟨rfl,.inr (.inr ⟨_,rfl,List.prefix_refl _⟩)⟩⟩

theorem put_cut (p : a <+: (put s v xs).events) (c i) :
    SafePut c (applyCell c a) i (applyInput i a) xs (put s v xs).code := by
  by_cases op : v.openOK = true
  · simp only [put,op,if_true] at p ⊢
    rcases FileWrite.prefix_split p with early | ⟨b,rfl,h⟩
    · exact while_staging early c i _
    rw [cell_append,staging,input_append,input_append,input_fixed]
    exact finishing h c i
  · simp only [put,if_neg op] at p
    exact pre_open (p.trans (List.prefix_append [Act.openTemp] [Act.truncate])) c i xs _

end KeyValue
