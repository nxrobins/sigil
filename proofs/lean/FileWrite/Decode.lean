import FileWrite.Provider

namespace FileWrite

theorem fits {p size cap a n} :
    window size cap p = .ok (a,n) ↔
    0 ≤ p.ptr.toInt ∧ 0 ≤ p.len.toInt ∧ p.ptr.toInt.toNat = a ∧
    p.len.toInt.toNat = n ∧ n ≤ cap ∧ a + n ≤ size := by
  unfold window
  constructor
  · intro h
    (repeat' split at h) <;> first | contradiction | (cases h; omega)
  · rintro ⟨hp,hl,rfl,rfl,hc,hs⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem exact_copy {p m cap xs} (h : copy m cap p = .ok xs) :
    0 ≤ p.ptr.toInt ∧ 0 ≤ p.len.toInt ∧ xs.length = p.len.toInt.toNat ∧
    xs.length ≤ cap ∧ p.ptr.toInt.toNat + xs.length ≤ m.length ∧
    xs = (m.drop p.ptr.toInt.toNat).take p.len.toInt.toNat := by
  unfold copy at h
  split at h
  · contradiction
  · rename_i a n eq
    obtain ⟨hp,hl,rfl,rfl,hc,hs⟩ := fits.mp eq
    cases h
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    exact ⟨hp,hl,rfl,hc,hs,rfl⟩

theorem decoded {g s xs} :
    decode g = .ok (s,xs) ↔
    ∃ m raw, g.memory = some m ∧ g.bumpExport = true ∧
      copy m pathCap g.path = .ok raw ∧
      String.fromUTF8? (ByteArray.mk raw.toArray) = some s ∧
      copy m bodyCap g.body = .ok xs := by
  constructor
  · unfold decode
    intro h
    split at h
    · rename_i m hm hb
      split at h
      · contradiction
      · rename_i raw hr
        split at h
        · contradiction
        · rename_i name hs
          split at h
          · contradiction
          · rename_i body hx
            cases h
            exact ⟨m,raw,hm,hb,hr,hs,hx⟩
    · contradiction
  · rintro ⟨m,raw,hm,hb,hr,hs,hx⟩
    simp only [decode,hm,hb,hr,hs,hx]

theorem authorized_bytes {r w o xs} (h : Authorized r w o xs) :
    ∃ m raw, r.guest.memory = some m ∧ r.guest.bumpExport = true ∧
      raw.length ≤ pathCap ∧ xs.length ≤ bodyCap ∧
      raw = (m.drop r.guest.path.ptr.toInt.toNat).take r.guest.path.len.toInt.toNat ∧
      xs = (m.drop r.guest.body.ptr.toInt.toNat).take r.guest.body.len.toInt.toNat := by
  obtain ⟨_,d,_⟩ := h
  obtain ⟨m,raw,hm,hb,p,_,b⟩ := decoded.mp d
  obtain ⟨_,_,_,hp,_,ep⟩ := exact_copy p
  obtain ⟨_,_,_,hx,_,ex⟩ := exact_copy b
  exact ⟨m,raw,hm,hb,hp,hx,ep,ex⟩

end FileWrite
