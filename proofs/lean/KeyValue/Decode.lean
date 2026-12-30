import KeyValue.Provider

namespace KeyValue

theorem decoded {c i} : decode c = .ok i ↔
    c.input.exports = true ∧ ∃ raw,
    FileWrite.copy c.input.memory namespaceCap c.ns = .ok raw ∧
    String.fromUTF8? (ByteArray.mk raw.toArray) = some i.label ∧
    FileWrite.copy c.input.memory keyCap c.key = .ok i.key ∧ payload c = .ok i.op := by
  constructor
  · intro h
    unfold decode at h
    (repeat' split at h) <;> try contradiction
    rename_i exported _ raw copied _ label text _ key readKey _ op readValue
    cases h
    exact ⟨exported,raw,copied,text,readKey,readValue⟩
  · rintro ⟨ok,raw,ns,text,key,op⟩
    simp only [decode,ok,ns,text,key,op,if_true]

theorem value_copy {c xs} (h : payload c = .ok (.put xs)) :
    ∃ s, c.method = .put s ∧ FileWrite.copy c.input.memory valueCap s = .ok xs := by
  unfold payload at h
  (repeat' split at h) <;> cases h
  rename_i v method _ copied
  exact ⟨v,method,copied⟩

theorem exact_request {p c i s} (h : Permitted p c i s) :
    (∃ raw : Bytes, raw.length ≤ namespaceCap ∧
      String.fromUTF8? (ByteArray.mk raw.toArray) = some i.label) ∧
    i.key.length ≤ keyCap ∧
    i.key = (c.input.memory.drop c.key.ptr.toInt.toNat).take c.key.len.toInt.toNat ∧
    ∀ xs, i.op = .put xs → xs.length ≤ valueCap ∧ ∃ v, c.method = .put v ∧
      xs = (c.input.memory.drop v.ptr.toInt.toNat).take v.len.toInt.toNat := by
  obtain ⟨_,raw,hn,ht,hk,hv⟩ := decoded.mp h.1
  obtain ⟨_,_,_,nk,_,ek⟩ := FileWrite.exact_copy hk
  refine ⟨⟨raw,(FileWrite.exact_copy hn).2.2.2.1,ht⟩,nk,ek,?_⟩
  intro xs eq
  rw [eq] at hv
  obtain ⟨v,m,copy⟩ := value_copy hv
  obtain ⟨_,_,_,bound,_,exactValue⟩ := FileWrite.exact_copy copy
  exact ⟨bound,v,m,exactValue⟩

theorem no_grant {gs label} :
    first label gs = none ↔ ∀ g ∈ gs, g.1 ≠ label := by
  induction gs with
  | nil => simp [first]
  | cons g gs ih =>
    obtain ⟨name,root⟩ := g
    rw [first]
    split
    · rename_i eq
      subst name
      simp
    · rename_i ne
      rw [ih]
      simp [ne]

theorem refused {p c i} (d : decode c = .ok i)
    (h : ∀ g ∈ Policy.roots p i.op, g.1 ≠ i.label) :
    gate p c = .denied i := by
  simp only [gate,d,no_grant.mpr h]

end KeyValue
