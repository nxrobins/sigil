import HostSources.Stamp

namespace HostSources.Stamp

theorem masked (x : UInt64) : (x &&& 255).toUInt8 = x.toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt64.toBitVec_toUInt8,UInt64.toBitVec_toUInt8,UInt64.toBitVec_and,BitVec.setWidth_and]
  exact BitVec.and_allOnes

theorem byte_at (x : UInt64) {k : Nat} (h : k < 8) :
    octet x k = (x >>> UInt64.ofNat (8*k)).toUInt8 := by
  rw [octet,masked,Nat.mul_comm 8]
  by_cases eq : k = 0
  · subst k
    rw [if_pos rfl]
    exact congrArg UInt64.toUInt8 (UInt64.shiftRight_zero (a:=x)).symm
  rw [if_neg eq]
  apply UInt8.toBitVec_inj.mp
  rw [UInt64.toBitVec_toUInt8,UInt64.toBitVec_toUInt8]
  let n := (UInt64.ofNat (k*8)).toNat % 64
  change (x.toBitVec.sshiftRight n).setWidth 8 = (x.toBitVec >>> n).setWidth 8
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have lt : n + i < 64 := by unfold n; rw [UInt64.toNat_ofNat']; omega
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_ushiftRight,if_pos lt]
  simp [show ¬64 ≤ i by omega]

def writes : Nat → Bytes → List Event
  | _,[] => []
  | p,x :: xs => .store p x :: writes (p+1) xs

theorem emitted (p : UInt32) (t : UInt64) (low : p.toNat < 2147483648) :
    stores p t = writes p.toNat (little t) := by
  have h : stores p t = (List.range 8).map fun k =>
      Event.store (p.toNat+k) ((t >>> UInt64.ofNat (8*k)).toUInt8) := by
    apply List.map_congr_left
    intro k mem
    have bound := List.mem_range.mp mem
    rw [location p k low bound,byte_at _ bound]
  rw [h]
  rfl

def update (m : Bytes) : Event → Bytes
  | .store p x => m.set p x
  | _ => m

theorem replace (before old after xs : Bytes) (h : old.length = xs.length) :
    (writes before.length xs).foldl update (before ++ old ++ after) = before ++ xs ++ after := by
  induction xs generalizing old before with
  | nil => simp at h; simp [writes,h]
  | cons b bs ih =>
    cases old with
    | nil => simp at h
    | cons x tail =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have next := ih (before ++ [b]) tail h
      rw [writes,List.foldl_cons,update,List.append_assoc,
          List.set_append_right _ _ (Nat.le_refl _)]
      simpa [List.append_assoc] using next

theorem installed (m xs : Bytes) (p : Nat) (space : p + xs.length ≤ m.length) :
    (writes p xs).foldl update m = KeyValue.paste m p xs := by
  have len : ((m.drop p).take xs.length).length = xs.length := by
    rw [List.length_take,List.length_drop]; omega
  have eq := replace (m.take p) ((m.drop p).take xs.length) (m.drop (p+xs.length)) xs len
  rw [List.length_take_of_le (by omega),← List.drop_drop,List.append_assoc,
      List.take_append_drop,List.take_append_drop,List.drop_drop] at eq
  exact eq

theorem instructions (a b t p) (low : p.toNat < 2147483648) :
    run a b t p = some ([.sample,.allocate 8] ++ writes p.toNat (little t),
      (KeyValue.pack p.toNat 8).toNat) := by
  rw [stack,emitted p t low,packed_ok p low]

end HostSources.Stamp
