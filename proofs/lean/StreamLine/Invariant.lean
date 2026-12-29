import StreamLine.Contract

namespace StreamLine

def Reading (v : View) : Prop :=
  v.life = .both ∧ 10 ∉ v.received ∧ ¬EndRead v ∧ v.written = v.received

structure Writing (p : Policy) (v : View) (buf : Bytes) (found : Bool) : Prop where
  live : v.life = .both
  more : ¬EndRead v
  nonempty : buf ≠ []
  bound : buf.length ≤ p.capacity
  balance : v.written ++ buf = through v.received
  found_iff : found = true ↔ 10 ∈ v.received

def Good (p : Policy) (v : View) : Task → Prop
  | .start => v = {}
  | .read => Reading v
  | .write xs found => Writing p v xs found
  | .closeIn => v.life = .both ∧ Complete v
  | .closeOut => v.life = .output ∧ Complete v

def Next (p : Policy) (v : View) : Option Task → Prop
  | some t => Good p v t
  | none => v.life = .closed ∧ Complete v

variable {p : Policy} {v : View} {t : Task} {xs : Bytes} {f : Bool}

theorem allowed (a : Granted p) (g : Good p v t) : Permitted p v (request p t) := by
  refine ⟨a,?_⟩
  rcases a with ⟨diff,i,o,pos,_⟩
  cases t with
  | start => exact ⟨congrArg View.life g,i,o,diff⟩
  | read => exact ⟨g.1,i,rfl,pos,g.2⟩
  | write => exact ⟨g.live,o,g.nonempty,g.bound,g.balance⟩
  | closeIn => exact ⟨g.2,.inl ⟨g.1,i⟩⟩
  | closeOut => exact ⟨g.2,.inr ⟨g.1,o⟩⟩

theorem transfer (h : legal p t xs = true) : Transfer (request p t) xs := by
  cases t <;> simp_all [Transfer,legal,request,List.isPrefixOf_iff_prefix]

theorem output_prefix (g : Good p v t) : v.written <+: through v.received := by
  cases t with
  | start => change v = {} at g; subst v; exact List.prefix_rfl
  | read =>
    have h := through_clear g.2.1 []
    rw [g.2.2.2]
    simp only [List.append_nil,through] at h
    rw [h]
    exact List.prefix_rfl
  | write _ _ => exact ⟨_,g.balance⟩
  | closeIn | closeOut => exact g.2.1 ▸ List.prefix_rfl

theorem next_prefix {r} (g : Next p v r) : v.written <+: through v.received := by
  cases r with
  | some t => exact output_prefix (t := t) g
  | none => rw [g.2.1]; exact List.prefix_rfl

theorem read_progress (a : Granted p) (g : Reading v) (bound : xs.length ≤ p.capacity) :
    Next p (record v (request p .read) xs) (advance .read xs) := by
  rcases g with ⟨live,clear,_,sent⟩
  cases xs with
  | nil =>
    refine ⟨live,?_,fun _ => ⟨_,a.2.2.2.1,rfl⟩⟩
    simpa [record,request,sent,through] using (through_clear clear []).symm
  | cons x xs =>
    refine Writing.mk live ?_ ?_ ?_ ?_ ?_
    · rintro ⟨_,_,bad⟩
      simp [record,request] at bad
    · rw [scan_eq]; exact through_nonempty (by simp)
    · exact Nat.le_trans (by simp [scan]; omega) bound
    · simp [record,request,sent,scan_eq,through_clear clear]
    · simp [record,request,clear]

theorem write_progress {buf : Bytes} (g : Writing p v buf f) (part : xs <+: buf) :
    Next p (record v (request p (.write buf f)) xs) (advance (.write buf f) xs) := by
  let w := record v (request p (.write buf f)) xs
  let rest := buf.drop xs.length
  have balance : w.written ++ rest = through v.received := by
    change (v.written ++ xs) ++ buf.drop xs.length = _
    rw [List.append_assoc,← g.balance]
    exact congrArg (v.written ++ ·) (by
      conv => lhs; lhs; rw [List.prefix_iff_eq_take.mp part]
      exact List.take_append_drop ..)
  simp only [advance,List.isEmpty_iff]
  by_cases h : rest = []
  · change buf.drop xs.length = [] at h
    rw [if_pos h]
    have full : w.written = through v.received := by simpa [show rest = [] from h] using balance
    cases f with
    | true =>
      refine ⟨g.live,full,?_⟩
      intro no
      exact False.elim (no (show 10 ∈ w.written from
        full.symm ▸ (through_lf _).mpr (g.found_iff.mp rfl)))
    | false =>
      have clear : 10 ∉ v.received := fun k => Bool.false_ne_true (g.found_iff.mpr k)
      refine ⟨g.live,clear,g.more,?_⟩
      exact full.trans (by simpa [through,record,request] using through_clear clear [])
  · rw [if_neg h]
    exact Writing.mk g.live g.more h (Nat.le_trans (by simp) g.bound)
      balance g.found_iff

theorem progress (a : Granted p) (g : Good p v t) (h : legal p t xs = true) :
    Next p (record v (request p t) xs) (advance t xs) := by
  have effect := transfer h
  cases t with
  | start =>
    change v = {} at g
    subst v
    exact ⟨rfl,by simp [record,request],by simp [EndRead,record,request],rfl⟩
  | read => exact read_progress a g effect
  | write => exact write_progress g effect.2
  | closeIn =>
    refine ⟨?_,g.2⟩
    simp [record,request,g.1]
  | closeOut =>
    refine ⟨?_,g.2⟩
    simp [record,request,g.1]

end StreamLine
