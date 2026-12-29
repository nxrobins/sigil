import DigestHost.Observed

namespace DigestHost

open KeyValue (Input Resource grow Space)
open DirectoryHost (exposure)

/-- After a successful installation of the fixed guest's argument.
    Startup faults and the runtime's own grant validation are outside this premise. -/
structure Installed (c : Call) (xs : Bytes) : Prop where
  exports : c.input.exports = true
  pointer : c.arg.ptr = 1024
  length : c.arg.len = Int32.ofNat xs.length
  bump : c.input.bump = 1024 + xs.length
  fits : c.input.bump ≤ c.input.memory.length
  placed : (c.input.memory.drop 1024).take xs.length = xs

variable {p : Package} {c : Call} {xs : Bytes} {f : Filter} {e : Evidence} {v : View}

theorem decoded (h : Installed c xs) (size : xs.length ≤ FileWrite.bodyCap) :
    plan c = .accepted xs := by
  have bound : xs.length < 2^31 := by unfold FileWrite.bodyCap at size; omega
  have copy := FileWrite.input_copy c.input.memory 1024 xs.length FileWrite.bodyCap (by decide)
    bound (h.bump ▸ h.fits) size
  have arg : c.arg = ⟨1024,Int32.ofNat xs.length⟩ := by rw [← h.pointer,← h.length]
  exact accepted.mpr ⟨h.exports,by rw [arg]; exact copy.trans (congrArg Except.ok h.placed)⟩

theorem ordinary (h : Installed c xs) (size : xs.length ≤ FileWrite.bodyCap) :
    c.input.bump < 2147483648 ∧ Success c {} xs := by
  obtain ⟨ex,hit⟩ := accepted.mp (decoded h size)
  unfold FileWrite.bodyCap at size
  have endBound : c.input.bump + c.k.size ≤ 5243968 := by
    rw [h.bump]
    cases c.k <;> simp [Kind.size,Kind.octets] <;> omega
  refine ⟨by omega,ex,hit,(fixed_size ..).mpr ⟨⟨by unfold KeyValue.word; omega,?_⟩,rfl,rfl⟩⟩
  by_cases fits : c.input.bump + c.k.size ≤ c.input.memory.length
  · exact .inl fits
  · have cap := (KeyValue.rounded c.input.memory.length (c.input.bump + c.k.size)).2.2.2
      (Nat.lt_of_not_ge fits)
    unfold KeyValue.page at cap
    exact .inr ⟨show KeyValue.capacity _ _ ≤ 16777216 from by omega,rfl⟩

theorem mandatory (h : Installed c xs) (size : xs.length ≤ FileWrite.bodyCap) (f : Filter) :
    ∃ v, verify canonical c {} f (expected c {} f (plan c)) = some v ∧
      invoke (template c.k) c.k c.input c.arg.ptr c.arg.len {} = some v ∧
      exposure v = .ok (digest c.k xs) := by
  obtain ⟨small,yes⟩ := ordinary h size
  exact required yes small h.fits f

theorem oversize (h : Installed c xs) (over : FileWrite.bodyCap < xs.length)
    (fits : xs.length < 2^31) :
    plan c = .invalid .tooLarge ∧ ∀ r, result c r (plan c) = ⟨c.input,-413⟩ ∧
      effects c r (plan c) = [] := by
  have arg : c.arg = ⟨1024,Int32.ofNat xs.length⟩ := by rw [← h.pointer,← h.length]
  have ptr : (1024 : Int32).toInt = 1024 := rfl
  have reject : plan c = .invalid .tooLarge := by
    simp [plan,h.exports,FileWrite.copy,FileWrite.window,arg,ptr,Int32.toInt_ofNat_of_lt fits,over,Int.not_lt.mpr (Int.natCast_nonneg xs.length)]
  exact ⟨reject,fun _ => by rw [reject]; exact ⟨rfl,rfl⟩⟩

theorem startup_trace {a b : Call} {u w : Bytes} {l m : Evidence} {x y : View}
    (left : verify p a {} f l = some x) (right : verify p b {} f m = some y)
    (same : a.k = b.k) (on : f.compiled = true) (enabled : f.exit = true)
    (installedA : Installed a u) (installedB : Installed b w)
    (shortA : u.length ≤ FileWrite.bodyCap) (shortB : w.length ≤ FileWrite.bodyCap) :
    l.diagnostics = m.diagnostics ↔ u.length = w.length := by
  have one := (iff_success left).mpr ⟨_,(ordinary installedA shortA).2⟩
  have two := (iff_success right).mpr ⟨_,(ordinary installedB shortB).2⟩
  rw [bump_visible left right same one two on enabled,installedA.bump,installedB.bump,
    Nat.add_left_cancel_iff]

end DigestHost
