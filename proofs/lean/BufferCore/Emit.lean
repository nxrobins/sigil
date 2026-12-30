import BufferCore.Increment

namespace BufferCore
namespace Counting
open Transform

structure InnerKeys (xs : Array UInt8) (j n q : Nat) (r : Regs) : Prop extends OuterKeys xs j n r where
  limit : r 81 = some (word (count xs j))
  iter : r 90 = some (word q)

theorem assemble {c : Nat} (hc : c ≤ 4096) :
    word (digit c 0).toNat + word (digit c 1).toNat * 256#64 +
      word (digit c 2).toNat * 65536#64 + word (digit c 3).toNat * 16777216#64 =
    word c := by
  rw [first,second hc,third hc,fourth hc,show word 0 = 0#64 by rfl]
  have mul : word (c/256) * 256#64 = word (c/256 * 256) := (BitVec.ofNat_mul _ _).symm
  rw [mul,add_word,show c%256 + c/256*256 = c by omega]
  simp

theorem address {xs : Array UInt8} {j k : Nat} (hx : xs.size ≤ 4096) (hj : j < 256)
    (hk : k < 4) :
    (word (ptr xs) + word j * 4#64 + word k).toNat = slot xs j+k := by
  have mul : word j * 4#64 = word (j*4) := (BitVec.ofNat_mul _ _).symm
  rw [mul,add_word,add_word,word_exact (by unfold ptr base; omega),slot]

set_option maxHeartbeats 1200000 in
theorem enter_bucket {xs r w j n} (hx : xs.size ≤ 4096) (hj : j < 256) (hf : w.fuel ≠ 0)
    (k : OuterKeys xs j n r) (space : Space xs xs.size w.heap) (bins : Bins xs xs.size w.heap) :
    ∃ r' w', run sort true 2 ⟨.live 14,r,w⟩ = ⟨.live 17,r',w'⟩ ∧
      InnerKeys xs j n 0 r' ∧ w'.fuel = w.fuel-1 ∧ w'.heap = w.heap := by
  have test : (word j).slt 256#64 = true :=
    (cmp j 256 (by omega) (by decide)).trans (decide_eq_true hj)
  have a1 : (word (ptr xs) + word j * 4#64 + 1#64).toNat = slot xs j+1 :=
    address hx hj (by decide)
  have a2 : (word (ptr xs) + word j * 4#64 + 2#64).toNat = slot xs j+2 :=
    address hx hj (by decide)
  have a3 : (word (ptr xs) + word j * 4#64 + 3#64).toNat = slot xs j+3 :=
    address hx hj (by decide)
  have c (i : Nat) (hi : i < 4) :
      w.heap.read (slot xs j+i) = some (digit (count xs j) i) := by
    rw [← full]
    exact cell space bins hj hi
  have c0 : w.heap.read (slot xs j) = some (digit (count xs j) 0) := c 0 (by decide)
  have hc : count xs j ≤ 4096 := by rw [← full]; exact Nat.le_trans (bounded ..) hx
  simp [run,step,sort,block,exec,finish,assign,put_get,k.index,k.bins,
    Bin.eval,test,hf,World.pay,World.load,slot_addr hx hj,a1,a2,a3,c0,
    c 1 (by decide),c 2 (by decide),c 3 (by decide),assemble hc,
    -BitVec.toNat_add,-BitVec.toNat_mul]
  refine ⟨_,_,⟨rfl,rfl⟩,⟨?_,?_,?_⟩,rfl,rfl⟩
  · constructor <;> simp [put_get,k.len,k.bins,k.dst,k.pos,k.index]
  · simp [put_get]
  · rfl


theorem emit {xs r w j n q} (hx : xs.size ≤ 4096) (hj : j < 256)
    (hn : n < xs.size) (hq : q < count xs j) (hf : w.fuel ≠ 0)
    (k : InnerKeys xs j n q r) (space : Space xs xs.size w.heap) :
    ∃ r', run sort true 2 ⟨.live 17,r,w⟩ =
      ⟨.live 17,r',w.pay.store (out xs+n) (UInt8.ofNat j)⟩ ∧ InnerKeys xs j (n+1) (q+1) r' := by
  have hc : count xs j ≤ 4096 := by rw [← full]; exact Nat.le_trans (bounded ..) hx
  have test : (word q).slt (word (count xs j)) = true :=
    (cmp q _ (by omega) (by omega)).trans (decide_eq_true hq)
  have addr : (word (out xs) + word n).toNat = out xs+n := by
    rw [add_word,word_exact (by unfold out ptr base; omega)]
  have store := space.write (show ptr xs ≤ out xs+n by unfold out; omega) (by omega)
  simp [run,step,sort,block,exec,finish,assign,put_get,k.iter,k.limit,k.dst,k.pos,k.index,
    Bin.eval,test,hf,World.pay,addr,store,word_exact (n := j) (by omega),nextWord,
    -BitVec.toNat_add]
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp [put_get,k.len,k.bins,k.dst,k.index]
  · simp [put_get,k.limit]
  · rfl

theorem leave_bucket {xs r w j n} (k : InnerKeys xs j n (count xs j) r)
    (hx : xs.size ≤ 4096) (hf : w.fuel ≠ 0) :
    ∃ r', run sort true 2 ⟨.live 17,r,w⟩ = ⟨.live 14,r',w.pay⟩ ∧ OuterKeys xs (j+1) n r' := by
  have hc : count xs j ≤ 4096 := by rw [← full]; exact Nat.le_trans (bounded ..) hx
  have test : (word (count xs j)).slt (word (count xs j)) = false := by
    rw [cmp _ _ (by omega) (by omega)]
    simp
  simp [run,step,sort,block,exec,finish,assign,put_get,k.iter,k.limit,k.index,
    Bin.eval,test,hf,nextWord]
  constructor <;> simp [put_get,k.len,k.bins,k.dst,k.pos]

def Written (xs : Array UInt8) (ys : List UInt8) (h : Heap) : Prop :=
  ∀ i < ys.length, h.cells (out xs+i) = ys[i]?

theorem append {xs ys h} (ok : Written xs ys h) (v : UInt8) :
    Written xs (ys ++ [v]) (h.write (out xs+ys.length) v) := by
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  by_cases lt : i < ys.length
  · rw [write_frame (by omega),List.getElem?_append_left lt,ok _ lt]
  · rw [show i = ys.length by omega,List.getElem?_append_right (Nat.le_refl _)]
    simp [Heap.write]

theorem keep_bins {xs i h} (ok : Bins xs i h) (n : Nat) (v : UInt8) :
    Bins xs i (h.write (out xs+n) v) := by
  intro j hj a ha
  rw [write_frame (by unfold slot out; omega),ok j hj a ha]

def part (xs : Array UInt8) (j q : Nat) :=
  buckets xs j ++ List.replicate q (UInt8.ofNat j)

theorem copies {xs r w j} (hx : xs.size ≤ 4096) (hj : j < 256)
    (keys : InnerKeys xs j (buckets xs j).length 0 r)
    (space : Space xs xs.size w.heap) (bins : Bins xs xs.size w.heap)
    (written : Written xs (buckets xs j) w.heap) (q : Nat)
    (hq : q ≤ count xs j) (hf : q ≤ w.fuel) :
    ∃ r' w', Reaches sort ⟨.live 17,r,w⟩ ⟨.live 17,r',w'⟩ (2*q) ∧
      InnerKeys xs j ((buckets xs j).length+q) q r' ∧ Space xs xs.size w'.heap ∧
      Bins xs xs.size w'.heap ∧ Written xs (part xs j q) w'.heap ∧ w'.fuel + q = w.fuel := by
  induction q with
  | zero =>
    exact ⟨r,w,⟨0,by decide,rfl⟩,keys,space,bins,by simpa [part] using written,rfl⟩
  | succ q ih =>
    obtain ⟨s,t,reach,k,live,preserved,values,f⟩ := ih (by omega) (by omega)
    have avail := room xs j hj
    obtain ⟨r',eq,k'⟩ := emit (w := t) hx hj (by omega) hq (by omega) k live
    refine ⟨r',_,(reach.chain ⟨2,Nat.le_refl _,eq⟩).weaken (by omega),k',
      live.keep (by unfold out; omega) _,keep_bins preserved _ _,?_,
      show t.fuel-1+(q+1) = w.fuel by omega⟩
    have value := append values (UInt8.ofNat j)
    simpa [part,List.replicate_succ',List.append_assoc,World.store,World.pay] using value


def price (xs : Array UInt8) := 1539 + 2 * xs.size
def clock (xs : Array UInt8) := 3079 + 7 * xs.size

theorem outer (xs : Array UInt8) (hx : xs.size ≤ 4096) (b j : Nat)
    (funds : price xs ≤ b) (hj : j ≤ 256) :
    ∃ r w, Reaches sort (start xs b) ⟨.live 14,r,w⟩
        (2053+5*xs.size+4*j+2*(buckets xs j).length) ∧
      OuterKeys xs j (buckets xs j).length r ∧ Space xs xs.size w.heap ∧
      Bins xs xs.size w.heap ∧ Written xs (buckets xs j) w.heap ∧
      w.fuel + 1026 + xs.size + 2*j + (buckets xs j).length = b := by
  unfold price at funds
  induction j with
  | zero =>
    obtain ⟨r,w,h,k,space,f,bins⟩ := counted xs hx b (by omega)
    exact ⟨r,w,h,k,space,bins,by simp [Written,buckets],f⟩
  | succ j ih =>
    obtain ⟨r,w,h,k,space,bins,values,f⟩ := ih (by omega)
    have avail := room xs j hj
    obtain ⟨r₁,w₁,enter,k₁,f₁,heap⟩ := enter_bucket (w := w) hx hj (by omega) k space bins
    obtain ⟨r₂,w₂,copied,k₂,live,preserved,written,f₂⟩ :=
      copies (w := w₁) hx hj k₁ (by rw [heap]; exact space) (by rw [heap]; exact bins)
        (by rw [heap]; exact values) (count xs j) (by omega) (by omega)
    obtain ⟨r',exit,k'⟩ := leave_bucket (w := w₂) k₂ hx (by omega)
    have steps := ((h.chain ⟨2,Nat.le_refl _,enter⟩).chain copied).chain ⟨2,Nat.le_refl _,exit⟩
    rw [buckets,List.length_append,List.length_replicate]
    exact ⟨r',_,steps.weaken (by omega),k',live,preserved,written,
      show w₂.fuel-1+1026+xs.size+2*(j+1)+((buckets xs j).length+count xs j) = b by omega⟩

theorem funded (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    Funded sort xs (sorted xs) (out xs) (price xs) (clock xs) := by
  intro spare
  obtain ⟨r,w,h,k,space,_,values,f⟩ :=
    outer xs hx (price xs+spare) 256 (by omega) (by decide)
  rw [size] at h k f
  unfold price at f
  let v := packed (out xs) xs.size
  have hf : w.fuel ≠ 0 := by omega
  have endAt : ∃ r', run sort true 2 ⟨.live 14,r,w⟩ =
      ⟨.done v,r',w.pay.send v⟩ := by
    have test : (word 256).slt 256#64 = false := by decide
    simp [run,step,sort,block,exec,finish,assign,put_get,k.index,k.dst,k.len,Bin.eval,
      test,hf,v,packed]
  obtain ⟨r',eq⟩ := endAt
  refine ⟨_,(h.chain ⟨2,Nat.le_refl _,eq⟩).weaken (by unfold clock; omega),?_⟩
  unfold Finished Region
  rw [(specification xs).1]
  have left := space.left
  refine ⟨rfl,show w.fuel-1 = spare by omega,
    show w.heap.floor ≤ out xs by unfold out; omega,space.right,?_⟩
  intro i hi
  have hval := values i (by rw [size]; exact hi)
  simpa [sorted,World.send,World.pay] using hval

theorem verified (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    Correct sort xs (sorted xs) (out xs) (price xs) (clock xs) ∧
    (sorted xs).toList.Pairwise (· ≤ ·) ∧
    ∀ v, (sorted xs).toList.count v = xs.toList.count v := by
  obtain ⟨len,order,same⟩ := specification xs
  exact ⟨correct hx (by omega) (funded xs hx),order,same⟩

end Counting
end BufferCore
