import DigestHost.Standard

namespace DigestHost.Standard

variable {k : Kind} {bs : Bytes}

theorem parameters (k : Kind) :
    (constants k).length = k.rounds ∧ 16 ≤ k.rounds ∧
    (k.rounds,k.size,k.block) = (if k = .sha256 then (64,32,64) else (80,64,128)) := by
  cases k <;> decide +kernel

theorem complete_words (size : bs.length = k.block) (i : Fin 16) :
    ((bs.drop (i.val * k.octets)).take k.octets).length = k.octets := by
  rw [List.length_take,List.length_drop,size]
  cases k <;> simp [Kind.block,Kind.octets] <;> omega

theorem retained (k block) {m n i} (later : m ≤ n) (idx : i < 16 + m) :
    (expand k block n)[i]'(by omega) = (expand k block m)[i] := by
  induction n with
  | zero => have : m = 0 := by omega
            subst m; rfl
  | succ n ih =>
    by_cases eq : m = n+1
    · subst m; rfl
    rw [expand,Vector.getElem_push_lt (by omega)]
    exact ih (by omega)

/-- The schedule specification uses only indexed equations. No default
    words, short zips or out-of-bounds indices stand for missing inputs. -/
structure Correct (k : Kind) (block : Bytes) (w : List Nat) : Prop where
  count : w.length = k.rounds
  input : ∀ i : Fin 16, w[i.val]'(by have := (parameters k).2.1; omega) = load k block i
  next : ∀ (n : Nat) (h : 16+n < w.length),
    w[16+n] = narrow k (upper k w[n+14] + w[n+9] + lower k w[n+1] + w[n])

theorem scheduled (k block) : Correct k block (schedule k block) := by
  have bound := (parameters k).2.1
  have length : (schedule k block).length = k.rounds := by simp [schedule]; omega
  refine ⟨length,?_,?_⟩
  · intro i
    unfold schedule
    rw [Vector.getElem_toList,retained k block (m:=0) (Nat.zero_le _) (by omega),expand,
      Vector.getElem_ofFn]
  · intro n h
    have le : n+1 ≤ k.rounds-16 := by omega
    unfold schedule
    simp only [Vector.getElem_toList]
    rw [retained k block le (by omega : 16+n < 16+(n+1)),expand,Vector.getElem_push_eq]
    have later : n ≤ k.rounds-16 := by omega
    rw [retained k block later (by omega : n+14 < 16+n),
      retained k block later (by omega : n+9 < 16+n),
      retained k block later (by omega : n+1 < 16+n),
      retained k block later (by omega : n < 16+n)]

theorem unique {u v} (x : Correct k bs u) (y : Correct k bs v) : u = v := by
  have len := x.count.trans y.count.symm
  apply List.ext_getElem len
  intro i hi hj
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < 16
    · exact (x.input ⟨i,small⟩).trans (y.input ⟨i,small⟩).symm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
    rw [x.next n hi,y.next n hj,ih (n+14) (by omega) (by omega) (by omega),
      ih (n+9) (by omega) (by omega) (by omega),
      ih (n+1) (by omega) (by omega) (by omega),ih n (by omega) (by omega) (by omega)]

theorem full_steps (k block) : (steps k block).length = k.rounds := by
  rw [steps,List.length_zip,(scheduled k block).count,(parameters k).1,Nat.min_self]

end DigestHost.Standard
