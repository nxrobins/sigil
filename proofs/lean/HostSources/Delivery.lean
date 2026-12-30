import HostSources.Protocol

namespace HostSources
open KeyValue (Input Resource output pack Enough Space grow paste capacity)

def EnoughFor (i : Input) (r : Resource) (n : Nat) :=
  i.exports = true ∧ i.bump ≤ i.memory.length ∧ i.bump < 2147483648 ∧
  Space i r (i.bump + n) ∧ r.canBump = true ∧ r.canCopy = true

def returned (x : Result) :=
  (x.after.memory.drop (x.code.toNat / KeyValue.word)).take (x.code.toNat % KeyValue.word)

def Delivered (i : Input) (xs : Bytes) (r : Result) :=
  r.code = pack i.bump xs.length ∧ 0 ≤ r.code ∧ r.code < 9223372036854775808 ∧
  returned r = xs ∧ r.after.bump = i.bump + xs.length ∧
  r.after.memory.take i.bump = i.memory.take i.bump ∧
  r.after.memory.drop r.after.bump = (grow i r.after.bump).drop r.after.bump ∧
  r.after.memory.length = capacity i.memory.length r.after.bump ∧
  [.copy i.bump xs.length,.exit r.code xs.length,.reply r.code] <:+ r.log

theorem delivered {i r xs} (small : xs.length ≤ KeyValue.valueCap)
    (enough : EnoughFor i r xs.length) (g pre) :
    Delivered i xs (record pre (deliver g i r xs)) := by
  obtain ⟨yes,ptr,lo,room,bump,copy⟩ := enough
  have ok : Enough i r xs := ⟨small,room,bump,copy⟩
  obtain ⟨pos,top,hi,len⟩ := KeyValue.unpack lo small
  obtain ⟨a,b,c,d⟩ := KeyValue.placement ok ptr
  rw [KeyValue.delivered ok] at a b c d
  rw [deliver,if_pos yes,KeyValue.delivered ok]
  refine ⟨rfl,pos,top,?_,rfl,a,c,d,?_⟩
  · simp only [returned,record,hi,len]; exact b
  · refine ⟨pre ++ [.lookup] ++
        (if i.bump + xs.length > i.memory.length then [.growth (i.bump + xs.length)] else []) ++
        [.bump (i.bump + xs.length)],?_⟩
    simp [record,stages]

theorem draw_fixed {a i s} (ok : Allowed a) (room : EnoughFor i s.resource a.toInt.toNat)
    (x) : Delivered i (seeded x a.toInt.toNat) (draw (.fixed x) i s a) := by
  rw [fixed ok]
  exact delivered (by rw [exact_length]; exact small ok) (by rw [exact_length]; exact room) _ _

theorem draw_live {a i s xs} (ok : Allowed a) (room : EnoughFor i s.resource a.toInt.toNat)
    (src : s.entropy = .data xs) (full : xs.length = a.toInt.toNat) :
    Delivered i xs (draw .live i s a) := by
  rw [secure ok src full]
  exact delivered (by rw [full]; exact small ok) (by rw [full]; exact room) _ _

theorem format {g i r xs} {pre : List Action} (n : xs.length ≤ KeyValue.valueCap) :
    let y := record pre (deliver g i r xs)
    (y.code = -500 ∧
        (y.after = i ∨ y.after = {i with memory := grow i (i.bump+xs.length)} ∨
          y.after = {i with memory := grow i (i.bump+xs.length),bump := i.bump+xs.length})) ∨
    (i.exports = true ∧ Enough i r xs ∧
        y.code = pack i.bump xs.length ∧
        y.after = ⟨paste (grow i (i.bump+xs.length)) i.bump xs,i.bump+xs.length,i.exports⟩) := by
  by_cases yes : i.exports = true
  · simp only [record,deliver,yes,if_true,output,if_neg (Nat.not_lt.mpr n)]
    split
    · exact .inl ⟨rfl,.inl rfl⟩
    · rename_i space
      split
      · exact .inl ⟨rfl,.inr (.inl rfl)⟩
      · rename_i set
        split
        · exact .inl ⟨rfl,.inr (.inr rfl)⟩
        · rename_i copy
          exact .inr ⟨trivial,⟨n,Classical.byContradiction space,by simpa using set,by simpa using copy⟩,rfl,rfl⟩
  · rw [deliver,if_neg yes]; exact .inl ⟨rfl,.inl rfl⟩

theorem advance_on_error {a i} (ok : Allowed a) (none : i.exports = false) (x s) :
    let n := a.toInt.toNat
    draw (.fixed x) i s a =
      ⟨[.enter true,.words (count n),.lookup,.reply (-500)],i,.fixed (advance (count n) x),-500⟩ := by
  rw [fixed ok]; simp [record,deliver,none,failure]

theorem copy_error {a i s} (ok : Allowed a) (yes : i.exports = true)
    (room : Space i s.resource (i.bump + a.toInt.toNat))
    (bump : s.resource.canBump = true) (no : s.resource.canCopy = false) (x) :
    let y := draw (.fixed x) i s a
    let n := a.toInt.toNat
    y.code = -500 ∧ y.next = .fixed (advance (count n) x) ∧
      y.after = ⟨grow i (i.bump + n),i.bump+n,true⟩ := by
  rw [fixed ok]
  simp only [record,deliver,yes,if_true,output,exact_length,if_neg (Nat.not_lt.mpr (small ok)),
    if_neg (not_not_intro room),bump,no]
  exact ⟨rfl,trivial,rfl⟩

end HostSources
