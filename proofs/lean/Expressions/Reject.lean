import Expressions.Malformed

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

open BufferCore (word base)

def bytes (xs : Array UInt8) := xs.toList.map UInt8.toBitVec

def spec (g : Guest) (xs : Array UInt8) : Bytes :=
  match g with
  | .interpreter => interpret (bytes xs)
  | .compiler => compile (bytes xs)

def invalidStart (xs : Array UInt8) := xs.size < 9 ∨ xs[0]? ≠ some 0

theorem required (t : Term) : 9 ≤ (source t).length ∧ (source t)[0]? = some 0 := by
  induction t with
  | const w => exact ⟨Nat.le_refl _,rfl⟩
  | unary op x h =>
    have e : source (.unary op x) = source x ++ (Token.one op).bytes := by
      simp [source,Term.tokens]
    rw [e,List.length_append,List.getElem?_append_left (by omega)]
    exact ⟨by omega,h.2⟩
  | binary op x y h _ =>
    have e : source (.binary op x y) = source x ++ (source y ++ (Token.two op).bytes) := by
      simp [source,Term.tokens]
    rw [e,List.length_append,List.getElem?_append_left (by omega)]
    exact ⟨by omega,h.2⟩

theorem invalid_spec (g : Guest) {xs} (early : invalidStart xs) : spec g xs = bad := by
  have invalid : parse (bytes xs) = none := by
    apply (malformed _).mpr
    rintro ⟨t,h⟩
    have k := required t
    rw [h] at k
    simp only [bytes,List.length_map,Array.length_toList,List.getElem?_map,
      Array.getElem?_toList] at k
    rcases early with lt|ne
    · omega
    obtain ⟨v,hv,z⟩ := Option.map_eq_some_iff.mp k.2
    exact ne (hv.trans (congrArg some (UInt8.toBitVec_inj.mp z)))
  cases g <;> simp [spec,interpret,compile,compilation,evaluates,invalid]

def readBack (s : State) : Option Bytes := do
  let .done pack := s.phase | none
  guard (pack.toNat < 2^63)
  let a := pack.toNat / 2^32
  let n := pack.toNat % 2^32
  guard (n ≤ 5242880 ∧ a + n ≤ 65536)
  (List.range n).mapM fun j => (s.world.heap.read (a+j)).map UInt8.toBitVec

theorem packed_error {xs : Array UInt8} (h : xs.size ≤ bound) :
    (failureWord xs).toNat = ptr xs * 4294967296 + 1 := by
  have v : failureWord xs = word (ptr xs * 4294967296 + 1) := by
    unfold failureWord word
    rw [BitVec.ofNat_add,BitVec.ofNat_mul]
    rfl
  rw [v,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  unfold ptr base
  unfold bound at h
  omega

theorem failure_ptr {xs : Array UInt8} (h : xs.size ≤ bound) :
    (failureWord xs).toNat < 2^63 ∧ (failureWord xs).toNat / 2^32 = ptr xs ∧
    (failureWord xs).toNat % 2^32 = 1 ∧ ptr xs + 1 ≤ 65536 := by
  rw [packed_error h]
  have small : ptr xs ≤ 5120 := by unfold bound at h; unfold ptr base;omega
  refine ⟨by omega,?_,?_,by omega⟩
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by decide : 0 < 4294967296)]
    exact Nat.zero_add _
  rw [Nat.add_comm,Nat.add_mul_mod_self_right]

theorem byte_result {g xs b n w} (h : xs.size ≤ bound) (done : failed g xs b n w)
    (cell : w.heap.read (ptr xs) = some 1) :
    readBack (runAt (reference g).meter false n (start xs b)) = some bad := by
  obtain ⟨r,eq⟩ := done
  obtain ⟨sign,a,len,hi⟩ := failure_ptr h
  rw [eq,readBack]
  simp [World.send,sign,a,len,hi,guard,List.range_succ,cell]
  rfl

theorem tag_ready (g xs b) :
    (placed g xs b).pay.heap.read (ptr xs) = some 1 := by
  change ((initialHeap g xs).write (ptr xs) 1).read (ptr xs) = _
  have h := output_slot g xs
  rw [Heap.read,if_pos]
  · simp [Heap.write]
  · exact ⟨Nat.le_add_right _ _,h.2⟩

theorem early_return (g : Guest) {xs : Array UInt8} (h : xs.size ≤ bound)
    (early : invalidStart xs) (b : Nat) :
    ∃ n ≤ 5, readBack (runAt (reference g).meter false n (start xs (b+1))) =
      some (spec g xs) := by
  rw [invalid_spec g early]
  cases head : xs[0]? with
  | none =>
    have sz := Array.getElem?_eq_none_iff.mp head
    have eq : xs = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    subst xs
    exact ⟨4,by decide,byte_result h (empty g b) (tag_ready ..)⟩
  | some v =>
    by_cases z : v = 0
    · subst v
      have short : xs.size < 9 := early.resolve_right (fun ne => ne head)
      exact ⟨5,by decide,byte_result h (short_literal g short b head) (tag_ready g xs (b+1))⟩
    exact ⟨5,by decide,byte_result h (operator_first g h b head z) (tag_ready g xs (b+1))⟩

end Air

end Expressions
