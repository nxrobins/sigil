import HttpBody.Reader

namespace HttpBody
open HttpHost KeyValue

theorem closure {b xs e t} : closeAt b xs e = some t ↔
    b = ⟨xs,e⟩ ∧ t = .closed b := by
  simp [closeAt,eq_comm]

theorem transfer {cap} {b : HttpHost.Read} {xs x t}
    (part : xs <+: b.bytes) (safe : b.bytes.length ≤ cap+1)
    (h : consume cap b xs x = some t) :
    t.valid cap ∧ t.bytes = xs ++ appendBytes (.input x) ∧
    ((∃ ys, t = .taking b ys) ∨ t = .closed b) := by
  cases x <;> simp [consume,closure,appendBytes] at h ⊢ <;>
    grind [Cursor.valid,Cursor.bytes]

theorem single {cap s t x} (safe : Cursor.valid cap s)
    (ok : move cap s x = some t) :
    t.valid cap ∧ t.bytes = s.bytes ++ appendBytes x ∧
    (∀ b, s = .closed b → t = .closed b) := by
  cases s with
  | idle =>
    cases x with
    | post a => cases a <;> cases ok; simp [Cursor.valid,Cursor.bytes,appendBytes]
    | _ => simp [move] at ok <;> grind [Cursor.valid,Cursor.bytes,appendBytes]
  | taking b xs =>
    cases x with
    | input p =>
      obtain ⟨v,bs,_⟩ := transfer safe.1 safe.2 ok
      exact ⟨v,bs,by simp⟩
    | release =>
      obtain ⟨rfl,rfl⟩ := closure.mp ok
      exact ⟨safe.2,by simp [Cursor.bytes,appendBytes],by simp⟩
    | _ => contradiction
  | closed b =>
    cases x <;> simp [move] at ok <;> grind [appendBytes]

theorem append_check {cap s xs ys} :
    check cap s (xs ++ ys) = (check cap s xs).bind fun u => check cap u ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [check,ih,Option.bind_assoc]

theorem ledger {cap s t xs} (safe : Cursor.valid cap s)
    (ok : check cap s xs = some t) :
    t.valid cap ∧ t.bytes = s.bytes ++ xs.flatMap appendBytes ∧
    (∀ b, s = .closed b → t = .closed b) := by
  induction xs generalizing s with
  | nil => cases ok; simp [safe]
  | cons x xs ih =>
    obtain ⟨u,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨su,bs,keep⟩ := single safe h
    obtain ⟨st,more,frozen⟩ := ih su rest
    exact ⟨st,by simp [more,bs],fun b e => frozen b (keep b e)⟩

theorem exact_bytes {xs t} (ok : trace xs = some t) :
    t.valid valueCap ∧ t.bytes = received xs ∧ t.bytes.length ≤ valueCap + 1 := by
  obtain ⟨v,e,_⟩ := ledger (s:=.idle) trivial ok
  refine ⟨v,e,?_⟩
  cases t with
  | idle => exact Nat.zero_le _
  | taking _ _ => exact Nat.le_trans v.1.length_le v.2
  | closed _ => exact v

theorem every_prefix {xs ys t} (ok : trace (xs ++ ys) = some t) :
    ∃ s, trace xs = some s ∧ s.valid valueCap ∧ s.bytes = received xs ∧
      s.bytes <+: t.bytes ∧ t.bytes = s.bytes ++ received ys ∧
      (∀ b, s = .closed b → t = .closed b) := by
  unfold trace at ok
  rw [List.filterMap_append,append_check] at ok
  obtain ⟨s,left,right⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨valid,e,_⟩ := exact_bytes left
  obtain ⟨_,f,k⟩ := ledger valid right
  exact ⟨s,left,valid,e,⟨_,f.symm⟩,f,k⟩

end HttpBody
