import CsvRead.Entry
namespace CsvRead
set_option maxHeartbeats 2000000

variable {p n i k : Nat} {rs : Reads} {f : Frame} {mem : Memory} {x : UInt8}

theorem compare_index (m : Memory) (r : Registers f p n i k rs) :
    ∃ g, execute m checkIndex f = some g ∧ Registers g p n i k rs ∧
      test m exitTest g = some (decide (n ≤ i),g) := by
  obtain ⟨ptr,len,idx,cut,stk,hist⟩ := r
  simp [checkIndex,execute,doOp,Frame.push,Frame.assign,stk,idx,len]
  refine ⟨⟨ptr,len,idx,cut,rfl,hist⟩,?_⟩
  by_cases stop : n ≤ i
  · simp [test,exitTest,execute,doOp,Frame.push,bit,stop,Nat.not_lt.mpr stop]
  · simp [test,exitTest,execute,doOp,Frame.push,bit,stop,Nat.lt_of_not_ge stop]

theorem output (r : Registers f p n i k rs) (base : p ≤ memoryLimit) (size : k ≤ fileLimit) :
    returned f pack = some (packed p k,rs) := by
  obtain ⟨ptr,_,_,cut,stk,hist⟩ := r
  have mulLo : 0 ≤ (p : Int) * 4294967296 := by omega
  have mulHi : (p : Int) * 4294967296 < 9223372036854775808 := by
    unfold memoryLimit at base; omega
  have lo : 0 ≤ (p : Int) * 4294967296 + k := by omega
  have hi : (p : Int) * 4294967296 + k < 9223372036854775808 := by
    unfold memoryLimit at base; unfold fileLimit at size; omega
  simp [returned,pack,execute,doOp,Frame.push,Frame.assign,stk,hist,ptr,cut,numeric,
    word,mulLo,mulHi,lo,hi,packed]

theorem extend_ok (f : Frame) (x : Int) (lo : 0 ≤ x) (hi : x < 4294967296) :
    doOp mem .extend (f.push x) = some (f.push x) := by
  simp [Frame.push,doOp,lo,hi]

theorem wrap_ok (f : Frame) (x : Int) (lo : 0 ≤ x) (hi : x < 4294967296) :
    doOp mem .wrap (f.push x) = some (f.push x) := by
  simp [Frame.push,doOp,lo,hi]

theorem extend_test (f : Frame) (v : Int) (tail : Segment) (lo : 0 ≤ v) (hi : v < 4294967296) :
    test mem (.extend :: tail) (f.push v) =
      test mem tail (f.push v) := by
  unfold test
  rw [execute,extend_ok f _ lo hi]
  rfl

theorem wrap_test (f : Frame) (v : Int) (tail : Segment) (lo : 0 ≤ v) (hi : v < 4294967296) :
    test mem (.wrap :: tail) (f.push v) =
      test mem tail (f.push v) := by
  unfold test
  rw [execute,wrap_ok f _ lo hi]
  rfl

theorem test_step (m : Memory) (i : Op) (f g : Frame) (ops : Segment)
    (e : doOp m i f = some g) :
    test m (i :: ops) f = test m ops g := by
  unfold test
  rw [execute,e]
  rfl

theorem load_step (f : Frame) (address : Nat) (tail : Segment) (atByte : mem address = some x) :
    test mem (.load :: .extend :: tail) (f.push address) =
      test mem tail ({f with reads := (address,x)::f.reads}.push x.toNat) := by
  have byte : (x.toNat : Int) < 4294967296 := by have := x.toNat_lt; omega
  have h : doOp mem .load (f.push address) =
      some ({f with reads := (address,x)::f.reads}.push x.toNat) := by
    simp [Frame.push,doOp,atByte]
  exact (test_step mem .load _ _ (.extend :: tail) h).trans
    (extend_test _ _ tail (Int.natCast_nonneg _) byte)

theorem read_cell (r : Registers f p n i k rs) (address : Nat)
    (atByte : mem address = some x) :
    ∃ g, test mem [.load,.extend,.set 13,.get 10,.get 7,.eq,.set 15,.get 15]
        (f.push address) = some (decide (k = n),g) ∧
      Registers g p n i k ((address,x)::rs) ∧ g.locals 13 = ↑x.toNat := by
  obtain ⟨ptr,len,off,cut,stk,hist⟩ := r
  rw [load_step f address _ atByte]
  simp [test,execute,doOp,Frame.push,Frame.assign,stk,hist,len,cut]
  refine ⟨_,⟨?_,rfl⟩,⟨ptr,len,off,cut,rfl,rfl⟩,rfl⟩
  by_cases h : k = n <;> simp [bit,h] <;> omega

theorem add_pointer (r : Registers f p n i k rs)
    (safe : (p : Int) + i < 9223372036854775808) (m : Memory) (ops : Segment) :
    ∃ g, Registers g p n i k rs ∧
      test m (.get 5 :: .get 11 :: .add :: .set 14 :: .get 14 :: ops) f =
        test m ops (g.push (↑(p+i : Nat))) := by
  obtain ⟨ptr,len,off,cut,stk,hist⟩ := r
  have pos : 0 ≤ (p : Int) + i := by omega
  refine ⟨{f with locals := fun y => if y = 14 then ↑p + ↑i else f.locals y},
    ⟨ptr,len,off,cut,stk,hist⟩,?_⟩
  simp [test,execute,doOp,Frame.push,Frame.assign,numeric,stk,ptr,off,pos,safe]

theorem fetch_address (r : Registers f p n i k rs) (base : p ≤ memoryLimit)
    (idx : i < fileLimit) (m : Memory) (ops : Segment) :
    ∃ g, Registers g p n i k rs ∧
     test m (.get 5 :: .get 11 :: .add :: .set 14 :: .get 14 :: .wrap :: ops) f =
       test m ops (g.push (↑(p+i : Nat))) := by
  have bound : ((p+i : Nat) : Int) < 4294967296 := by
    unfold memoryLimit at base; unfold fileLimit at idx; omega
  obtain ⟨g, v, h⟩ := add_pointer r (by omega) m (.wrap :: ops)
  exact ⟨g,v,h.trans (wrap_test g _ ops (Int.natCast_nonneg _) bound)⟩

theorem read_byte (r : Registers f p n i k rs) (base : p ≤ memoryLimit) (idx : i < fileLimit)
    (atByte : mem (p+i) = some x) :
    ∃ g, test mem loadNext f = some (decide (k = n),g) ∧
      Registers g p n i k ((p+i,x)::rs) ∧ g.locals 13 = ↑x.toNat := by
  obtain ⟨g,v,addr⟩ := fetch_address r base idx mem
    [.load,.extend,.set 13,.get 10,.get 7,.eq,.set 15,.get 15]
  unfold loadNext
  rw [addr]
  exact read_cell v _ atByte

theorem inc (m : Memory) (r : Registers f p n i k rs) (bound : i < fileLimit) :
    ∃ g, execute m advance f = some g ∧ Registers g p n (i+1) k rs := by
  obtain ⟨ptr,len,off,cut,stk,hist⟩ := r
  have pos : 0 ≤ (i : Int) + 1 := by omega
  have safe : (i : Int) + 1 < 9223372036854775808 := by unfold fileLimit at bound; omega
  simp [advance,execute,doOp,Frame.push,Frame.assign,numeric,stk,off,pos,safe]
  exact ⟨ptr,len,by simp,cut,rfl,hist⟩

end CsvRead
