import SolverHost.Witness

namespace RuntimeImports.WireCheck
open SolverHost SolverHost.CNF

def Clean (xs : Bytes) := (∃ s, ascii s = xs) ∧ (0 : UInt8) ∉ xs

theorem append {xs ys} (x : Clean xs) (y : Clean ys) : Clean (xs ++ ys) := by
  obtain ⟨⟨s,rfl⟩,n⟩ := x
  obtain ⟨⟨t,rfl⟩,m⟩ := y
  refine ⟨⟨s ++ t,?_⟩, by simp [n,m]⟩
  simp [ascii,String.toUTF8,String.toByteArray_append,ByteArray.data_append]

theorem join {α : Type} (l : List α) {f : α → Bytes} (ok : ∀ x, Clean (f x)) :
    Clean (l.flatMap f) := by
  induction l with
  | nil => exact ⟨⟨"",rfl⟩,by simp⟩
  | cons a l ih => exact append (ok a) ih

theorem name (a : Atom) : Clean (bits a) := by
  induction a with
  | nil => exact ⟨⟨"",rfl⟩,by decide⟩
  | cons b a ih =>
    change Clean ([digit b] ++ bits a)
    apply append _ ih
    cases b
    · exact ⟨⟨"0",rfl⟩,by decide⟩
    · exact ⟨⟨"1",rfl⟩,by decide⟩

theorem decl (a : Atom) : Clean (declaration a) :=
  append (append ⟨⟨"(declare-const v",rfl⟩,by decide +kernel⟩ (name a))
    ⟨⟨" Bool)",rfl⟩,by decide +kernel⟩

theorem sign (l : Literal) : Clean (literal l) := by
  unfold literal
  split
  · exact append (append ⟨⟨" v",rfl⟩,by decide⟩ (name l.atom)) ⟨⟨" ",rfl⟩,by decide⟩
  · exact append (append ⟨⟨" (not v",rfl⟩,by decide⟩ (name l.atom)) ⟨⟨")",rfl⟩,by decide⟩

theorem assertion (c : Clause) : Clean (clause c) :=
  append (append ⟨⟨"(assert (or false",rfl⟩,by decide +kernel⟩ (join c sign))
    ⟨⟨"))",rfl⟩,by decide⟩

theorem encoded (q : Formula) : Clean (wire q) :=
  append (join (variables q) decl)
    (append (xs:=[10]) ⟨⟨"\n",rfl⟩,by decide⟩ (join q assertion))

theorem valid {g q tail} (grant : g ≠ 0) (size : (wire q).length ≤ cap) :
    Valid (fresh g (wire q) tail) (wire q) := by
  obtain ⟨⟨s,h⟩,clean⟩ := encoded q
  apply ready_query grant size
  · rw [← h]
    simp [HttpHost.utf,ascii,String.toUTF8,String.fromUTF8?,s.isValidUTF8]
  · simpa using clean

theorem checked {g q tail n o cert} (grant : g ≠ 0) (bound : g ≤ 256)
    (size : (wire q).length ≤ cap) (paid : 0 < n) (ne : q ≠ [])
    (pass : accepts q (Observation.code o) cert = true) (f : Filter) :
    let c := fresh g (wire q) tail
    certify canonical c n o f (expected c n f (.solve (wire q) o)) q cert = some o.code :=
  required ⟨bound,paid⟩ (valid grant size) ne pass f

end RuntimeImports.WireCheck
