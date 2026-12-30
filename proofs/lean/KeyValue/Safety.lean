import KeyValue.Journal

namespace KeyValue

def Within (i : Input) (op : Op) (v : Service) (s : Slot) (c : Cell) (a : List Act) : Prop :=
  match op with
  | .get => applyCell c a = c
  | .put xs => SafePut c (applyCell c a) i (applyInput i a) xs (put s v xs).code
  | .delete => applyInput i a = i ∧ (applyCell c a = c ∨
      (applyCell c a = (⟨none,c.temporary⟩ : Cell) ∧ (delete v c).code = 0))

theorem within {i op v s c a} (part : a <+: (perform i s v c op).events) :
    Within i op v s c a := by
  cases op with
  | get => exact read_cut part
  | put xs => exact put_cut part c i
  | delete => exact delete_cut v c i part

def Safe (p : Policy) (c : Call) (v : Service) (db : Store) (j : Journal) :=
  (effects j = [] ∧ observe db j = db ∧ guest c.input j = c.input) ∨
    ∃ i s a, Permitted p c i s ∧
      a <+: (perform c.input s v (db s) i.op).events ∧
      effects j = a.map (fun e => (s,e)) ∧
      observe db j = replace db s (applyCell (db s) a) ∧
      guest c.input j = applyInput c.input a ∧
      Within c.input i.op v s (db s) a

variable {p : Policy} {c : Call} {v : Service} {db : Store} {j : Journal}

theorem every_cut (part : j <+: (run p c v db).journal) : Safe p c v db j := by
  have sub := earlier part
  cases grant : gate p c with
  | early f =>
    rw [run,grant] at part
    exact Or.inl (silent rfl part db c.input)
  | denied i => exact Or.inl ((denied grant v db).2 j part)
  | selected i s =>
    rw [run,grant,projection] at sub
    obtain ⟨a,eq,h⟩ := FileWrite.map_cut sub
    obtain ⟨files,mem⟩ := local_effect eq db c.input
    exact Or.inr ⟨i,s,a,selected_iff.mp grant,h,eq,files,mem,within h⟩

theorem untouched (part : j <+: (run p c v db).journal) (s)
    (absent : ¬ ∃ i, Permitted p c i s) :
    atSlot s j = [] ∧ observe db j s = db s := by
  rcases every_cut part with ⟨none,frame,_⟩ | ⟨i,t,a,perm,_,eff,frame,_⟩
  · simp [atSlot,none,frame]
  · have ne : t ≠ s := fun eq => absent ⟨i,eq ▸ perm⟩
    have empty : a.filterMap (fun _ => (Option.none : Option Act)) = [] := by
      clear eff frame
      induction a <;> simp_all
    simp [atSlot,eff,List.filterMap_map,Function.comp_def,frame,replace,ne,Ne.symm ne,empty]

theorem no_unauthorized_storage (part : j <+: (run p c v db).journal)
    (none : ∀ i s, ¬ Permitted p c i s) :
    effects j = [] ∧ observe db j = db ∧ guest c.input j = c.input := by
  rcases every_cut part with ok | ⟨i,s,_,perm,_⟩
  · exact ok
  · exact (none i s perm).elim

theorem selected_effect {i s} (perm : Permitted p c i s) (v db) :
    let r := run p c v db
    let localResult := perform c.input s v (db s) i.op
    r.code = localResult.code ∧
    observe db r.journal s = applyCell (db s) localResult.events ∧
    guest c.input r.journal = applyInput c.input localResult.events := by
  obtain ⟨res,store,mem⟩ := complete perm v db
  exact ⟨by rw [res]; rfl,by rw [store,replace,if_pos rfl],mem⟩

end KeyValue
