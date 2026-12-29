import KvShim.Events

namespace KvShim
open KeyValue

/-- First check the unrounded endpoint as the shim does. The store
    limiter then applies the same budget to the whole-page target. -/
def reserve (m : Input) (r : Resource) (n : Nat) : Bool :=
  if n ≥ word then false
  else if n ≤ m.memory.length then true
  else if n > r.budget then false
  else decide (capacity m.memory.length n ≤ r.budget) && r.canGrow

theorem room (m r n) : reserve m r n = true ↔ Space m r n := by
  have h := (rounded m.memory.length n).2.1
  unfold reserve Space
  (repeat' split) <;> simp_all <;> omega

theorem page_refusal {m : Input} {r : Resource} {n} (expand : m.memory.length < n) (raw : n ≤ r.budget)
    (whole : r.budget < capacity m.memory.length n) :
    n ≤ r.budget ∧ reserve m r n = false := by
  refine ⟨raw,?_⟩
  simp [← Bool.not_eq_true,room,Space,Nat.not_le.mpr expand,Nat.not_le.mpr whole]

def deliver (m : Input) (r : Resource) (bs : Bytes) : Route × List Act :=
  let n := m.bump + bs.length
  if bs.length > valueCap then (.large,[])
  else if !reserve m r n then (.copyFailed,[])
  else if !r.canBump then (.copyFailed,[.growTo n])
  else if !r.canCopy then (.copyFailed,[.growTo n,.bumpTo n])
  else (.delivered,[.growTo n,.bumpTo n,.copyTo m.bump bs])

def fromFile (i : Intent) (s : Slot) (m : Input) (v : Service) (c : Cell) : Facts :=
  match c.published with
  | none => {route := .readFailed, intent := i, slot := s}
  | some bs =>
    match v.readFailure with
    | some n => {route := .readFailed, intent := i, slot := s, bytes := bs.take n}
    | none =>
      let pair := deliver m v.resource bs
      {route := pair.1, intent := i, slot := s, bytes := bs, bump := m.bump, delivery := pair.2}

theorem delivery (m r bs) :
    let o := output m r bs
    let d := deliver m r bs
    d.2 = receive m bs o.stage ∧
    applyInput m d.2 = o.after ∧
    (d.1 = .delivered ↔ Enough m r bs) := by
  have same : (!reserve m r (m.bump+bs.length)) = true ↔
      ¬Space m r (m.bump+bs.length) := by simp [←room]
  suffices h : (deliver m r bs).2 = receive m bs (output m r bs).stage ∧
      ((deliver m r bs).1 = .delivered ↔ (output m r bs).stage = .delivered) by
    exact ⟨h.1,by rw [h.1,receive_after],h.2.trans output_ok⟩
  unfold deliver output
  simp only [same]
  (repeat' split) <;> first | contradiction | exact ⟨rfl,by simp⟩

theorem read_eq (i : Intent) (s m v c) (op : i.op = .get) :
    summary (fromFile i s m v c) = some (granted i s (KeyValue.read m v c)) := by
  obtain ⟨label,key,k⟩ := i
  cases op
  unfold fromFile KeyValue.read
  cases c.published with
  | none => rfl
  | some bs =>
    cases v.readFailure with
    | some n => rfl
    | none =>
      have same : (!reserve m v.resource (m.bump+bs.length)) = true ↔
          ¬Space m v.resource (m.bump+bs.length) := by simp [←room]
      dsimp only [deliver,output]
      simp only [same]
      split
      · rfl
      next small =>
        split
        · rfl
        split
        · rfl
        split
        · rfl
        have lo : 0 ≤ pack m.bump bs.length := Int.natCast_nonneg _
        have short : bs.length < word := by
          unfold valueCap FileWrite.bodyCap at small
          unfold word; omega
        have countOK : count .get (pack m.bump bs.length) = some bs.length := by
          rw [count,if_neg (Int.not_lt.mpr lo)]
          unfold pack word
          unfold word at short
          congr 1
          omega
        simp only [granted,countOK]
        rfl

end KvShim
