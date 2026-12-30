import DigestHost.Contract

namespace DigestHost
open KeyValue (Input Resource Stage output Enough pack Space grow word)
open DirectoryHost (exposure)

variable {p : Package} {c : Call} {r : Resource} {f : Filter} {e : Evidence} {v : View}
  {xs : Bytes}

theorem copy_error {i r k xs} (bad : ¬ Enough i r (digest k xs)) :
    (output i r (digest k xs)).value = -500 := by
  have size := capacity k xs
  unfold output
  simp only [KeyValue.valueCap,if_neg (Nat.not_lt.mpr size)]
  (repeat' split) <;> first | rfl | (apply False.elim; apply bad; exact ⟨size,by simp_all⟩)

def Fault (z : Int) := z = -400 ∨ z = -413 ∨ z = -500

theorem failures (ok : verify p c r f e = some v) (bad : ¬ ∃ xs, Success c r xs) :
    Fault v.value ∧ exposure v = .error (-v.value) := by
  suffices codes : Fault v.value by
    have lt : v.value < 0 := by unfold Fault at codes; omega
    exact ⟨codes,by simp [exposure,lt]⟩
  obtain ⟨_,_,rfl,_⟩ := verified.mp ok
  cases hit : plan c with
  | exports => exact .inr (.inr rfl)
  | invalid fault =>
    rcases invalid hit with h|h <;> simp [Fault,result,h]
  | accepted bs =>
    have no : ¬ Enough c.input r (digest c.k bs) := fun enough =>
      bad ⟨bs,(accepted.mp hit).1,(accepted.mp hit).2,enough⟩
    exact .inr (.inr (copy_error no))

theorem packed (ok : verify p c r f e = some v) (yes : Success c r xs) :
    let data := digest c.k xs
    v.value = pack c.input.bump c.k.size ∧
    v.after.bump = c.input.bump + c.k.size ∧ 0 ≤ v.value ∧
    v.value < 9223372036854775808 ∧
    v.value.toNat / word = c.input.bump ∧ v.value.toNat % word = c.k.size ∧
    v.after.memory = KeyValue.paste (grow c.input v.after.bump) c.input.bump data := by
  obtain ⟨_,_,rfl,abi⟩ := verified.mp ok
  obtain ⟨a,b,h⟩ := yes
  have bounds := KeyValue.unpack abi h.1
  rw [accepted.mpr ⟨a,b⟩,result]
  simp only [KeyValue.delivered h,digest_size] at *
  exact ⟨trivial,trivial,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,trivial⟩

theorem exact_result (ok : verify p c r f e = some v) (yes : Success c r xs)
    (ptr : c.input.bump ≤ c.input.memory.length) :
    let data := digest c.k xs
    v.after.memory.take c.input.bump = c.input.memory.take c.input.bump ∧
    (v.after.memory.drop c.input.bump).take c.k.size = data ∧
    v.after.memory.drop v.after.bump = (grow c.input v.after.bump).drop v.after.bump ∧
    exposure v = .ok data := by
  have h := packed ok yes
  obtain ⟨_,bump,pos,_,pin,n,_⟩ := h
  obtain ⟨left,body,right,len⟩ := KeyValue.placement yes.2.2 ptr
  have sz := (KeyValue.rounded c.input.memory.length (c.input.bump+c.k.size)).2.1
  have small := capacity c.k xs
  have nonzero : c.k.size ≠ 0 := by cases c.k <;> decide
  have mem : v.after.memory = (output c.input r (digest c.k xs)).after.memory := by
    rw [(verified.mp ok).2.2.1,(delivered_iff.mpr yes).1]; rfl
  rw [← mem] at left body right len
  simp only [digest_size] at body right len small
  refine ⟨left,body,by rw [bump]; exact right,?_⟩
  simp only [exposure,if_neg (Int.not_lt.mpr pos),pin,n,if_neg nonzero]
  rw [if_neg (by omega),body]

theorem iff_success (ok : verify p c r f e = some v) :
    0 ≤ v.value ↔ ∃ xs, Success c r xs := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro no
    have bad := (failures ok no).1
    unfold Fault at bad
    omega
  · rintro ⟨xs,yes⟩
    exact (packed ok yes).2.2.1

theorem delivered (ok : verify p c r f e = some v) (ptr : c.input.bump ≤ c.input.memory.length)
    {data} (vis : exposure v = .ok data) :
    ∃ xs, Success c r xs ∧ Standard.Answer c.k xs data ∧
      xs = (c.input.memory.drop c.arg.ptr.toInt.toNat).take c.arg.len.toInt.toNat ∧
      Event.compute c.k data ∈ e.actions := by
  have good : ∃ xs, Success c r xs := by
    apply Classical.byContradiction
    intro no
    have h := (failures ok no).2
    rw [vis] at h
    contradiction
  obtain ⟨bs,yes⟩ := good
  have eq := (exact_result ok yes ptr).2.2.2
  rw [vis] at eq
  have answer := Standard.answer.mpr (Except.ok.inj eq)
  exact ⟨bs,yes,answer,(valid_input (delivered_iff.mpr yes).1).2.2.2.2.2,
    (computed ok).mpr ⟨rfl,bs,yes.1,yes.2.1,answer⟩⟩

theorem required (yes : Success c r xs) (abi : c.input.bump < 2147483648)
    (ptr : c.input.bump ≤ c.input.memory.length) (filter) :
    ∃ v, verify canonical c r filter (expected c r filter (plan c)) = some v ∧
      invoke (template c.k) c.k c.input c.arg.ptr c.arg.len r = some v ∧
      exposure v = .ok (digest c.k xs) := by
  have ok := complete c r filter abi
  have raw := guest ok
  rw [show canonical.suite = standard from rfl,fixed] at raw
  exact ⟨_,ok,raw,(exact_result ok yes ptr).2.2.2⟩

end DigestHost
