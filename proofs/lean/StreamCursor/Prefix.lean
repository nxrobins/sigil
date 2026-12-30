import StreamCursor.Session
namespace StreamCursor
open StreamLine StreamBudget StreamController

theorem count (g p xs r d cs) :
    let z := execute g p xs r d cs
    z.marks.length = z.events.length+1 ∧ z.events.length+z.unused.length = cs.length := by
  induction cs generalizing r d with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases h : dispatch g p (xs.drop d.rd) r c with
    | none => simp [execute,h,freeze]
    | some x =>
      obtain ⟨a,u,gs⟩ := x
      obtain ⟨l,b⟩ := ih u (d.commit a)
      simp only [execute,h,prepend,List.length_cons]
      omega

theorem snapshot (g p xs r d cs n)
    (room : n ≤ (execute g p xs r d cs).events.length) :
    let z := execute g p xs r d cs
    let y := execute g p xs r d (cs.take n)
    y.unused = [] ∧ y.events = z.events.take n ∧ y.events.length = n ∧
    z.marks[n]? = some (mark y.handles y.pc) := by
  induction cs generalizing r d n with
  | nil => cases n <;> simp_all [execute,freeze]
  | cons c cs ih =>
    cases h : dispatch g p (xs.drop d.rd) r c with
    | none => cases n <;> simp_all [execute,freeze]
    | some x =>
      obtain ⟨a,u,gs⟩ := x
      cases n with
      | zero => simp [execute,h,prepend,freeze]
      | succ n =>
        simp only [execute,h,prepend,List.length_cons,Nat.succ_le_succ_iff] at room
        obtain ⟨ok,es,len,pt⟩ := ih u (d.commit a) n room
        simp only [List.take_succ_cons,execute,h,prepend,List.length_cons,
          List.getElem?_cons_succ,ok,es,pt]
        rw [←es,len]
        simp

theorem stall (g p xs r d cs extra)
    (bad : (execute g p xs r d cs).unused ≠ []) :
    let z := execute g p xs r d cs
    execute g p xs r d (cs ++ extra) = {z with unused := z.unused ++ extra} := by
  induction cs generalizing r d with
  | nil => exact False.elim (bad rfl)
  | cons c cs ih =>
    cases h : dispatch g p (xs.drop d.rd) r c with
    | none => simp [execute,h,freeze]
    | some x =>
      obtain ⟨a,u,gs⟩ := x
      simp only [execute,h,prepend] at bad
      simp only [List.cons_append,execute,h,ih u (d.commit a) bad,prepend]

end StreamCursor
