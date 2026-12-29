import BufferCore.Initialize

namespace BufferCore
namespace Counting
open Transform

theorem slot_addr {xs : Array UInt8} {j : Nat} (hx : xs.size ≤ 4096) (hj : j < 256) :
    (word (ptr xs) + word j * 4#64).toNat = slot xs j := by
  have mul : word j * 4#64 = word (j*4) := (BitVec.ofNat_mul _ _).symm
  rw [mul,add_word,word_exact (by unfold ptr base; omega),slot]

theorem slot_next {xs : Array UInt8} {j : Nat} (hx : xs.size ≤ 4096) (hj : j < 256) :
    (word (ptr xs) + word j * 4#64 + 1#64).toNat = slot xs j+1 := by
  have mul : word j * 4#64 = word (j*4) := (BitVec.ofNat_mul _ _).symm
  rw [mul,add_word,nextWord,word_exact (by unfold ptr base; omega),slot]

set_option maxHeartbeats 1200000 in
theorem increment {xs i r w} (hx : xs.size ≤ 4096) (hi : i < xs.size)
    (k : CountKeys xs i r) (space : Space xs 0 w.heap) (bins : Bins xs i w.heap)
    (hf : w.fuel ≠ 0) :
    let v := xs[i].toNat
    ∃ r' w', Reaches sort ⟨.live 4,r,w⟩ ⟨.live 4,r',w'⟩ 5 ∧
      CountKeys xs (i+1) r' ∧ w'.fuel = w.fuel-1 ∧
      w'.heap = change w.heap (slot xs v) (freq xs i v) := by
  intro v
  let c := freq xs i v
  let a := slot xs v
  have hv : v < 256 := xs[i].toNat_lt
  have hc : c ≤ 4096 := Nat.le_trans (bounded xs i v) (by omega)
  have test : (word i).slt (word xs.size) = true :=
    (cmp i _ (by omega) (by omega)).trans (decide_eq_true hi)
  have addr : (word base + word i).toNat = base+i := by
    rw [add_word,word_exact (by unfold base; omega)]
  have get0 : w.heap.read a = some (digit c 0) := cell space bins hv (k := 0) (by decide)
  have put0 : w.heap.writable a := store_bin space hv (k := 0) (by decide)
  have small0 := cmp (c%256) 255 (by omega) (by decide)
  change (word (c%256)).slt 255#64 = _ at small0
  have slot0 : (word (ptr xs) + word xs[i].toNat * 4#64).toNat = a := slot_addr hx hv
  by_cases low : c%256 < 255
  · suffices ∃ r' w', run sort true 4 ⟨.live 4,r,w⟩ = ⟨.live 4,r',w'⟩ ∧
        CountKeys xs (i+1) r' ∧ w'.fuel = w.fuel-1 ∧
        w'.heap = w.heap.write a (UInt8.ofNat (c%256+1)) by
      obtain ⟨r',w',eq,key,f,heap⟩ := this
      exact ⟨r',w',⟨4,by decide,eq⟩,key,f,by rw [change,if_pos low]; exact heap⟩
    have byte0 : (word (c%256+1)).toNat = c%256+1 := word_exact (by omega)
    simp [run,step,sort,block,exec,finish,assign,put_get,k.input,k.len,k.bins,k.index,
      Bin.eval,test,hf,World.pay,World.load,World.store,addr,space.read hi,slot0,get0,put0,
      first,small0,low,nextWord,byte0,-BitVec.toNat_add,-BitVec.toNat_mul]
    refine ⟨_,_,⟨rfl,rfl⟩,?_,rfl,rfl⟩
    constructor <;> simp [put_get,k.input,k.len,k.bins]
  · have upper : c / 256 < 255 := by omega
    have get1 : (w.heap.write a 0).read (a+1) = some (digit c 1) := by
      have read1 : w.heap.read (a+1) = some (digit c 1) := cell space bins hv (by decide)
      simpa [Heap.read,Heap.write] using read1
    have put1 : (w.heap.write a 0).writable (a+1) := store_bin (h := w.heap) space hv (k := 1) (by decide)
    have slot1 : (word (ptr xs) + word xs[i].toNat * 4#64 + 1#64).toNat = a+1 := slot_next hx hv
    have small1 : (word (c/256)).slt 255#64 = true :=
      (cmp _ 255 (by omega) (by decide)).trans (decide_eq_true upper)
    have byte1 : (word (c/256+1)).toNat = c/256+1 := word_exact (by omega)
    suffices ∃ r' w', run sort true 5 ⟨.live 4,r,w⟩ = ⟨.live 4,r',w'⟩ ∧
        CountKeys xs (i+1) r' ∧ w'.fuel = w.fuel-1 ∧
        w'.heap = (w.heap.write a 0).write (a+1) (UInt8.ofNat (c/256+1)) by
      obtain ⟨r',w',eq,key,f,heap⟩ := this
      exact ⟨r',w',⟨5,by decide,eq⟩,key,f,by rw [change,if_neg low]; exact heap⟩
    simp [run,step,sort,block,exec,finish,assign,put_get,k.input,k.len,k.bins,k.index,
      Bin.eval,test,hf,World.pay,World.load,World.store,addr,space.read hi,slot0,get0,put0,
      first,small0,low,nextWord,slot1,get1,put1,second hc,small1,byte1,
      -BitVec.toNat_add,-BitVec.toNat_mul]
    refine ⟨_,_,⟨rfl,rfl⟩,?_,rfl,rfl⟩
    constructor <;> simp [put_get,k.input,k.len,k.bins]


theorem count_loop (xs : Array UInt8) (hx : xs.size ≤ 4096) (b i : Nat)
    (hi : i ≤ xs.size) (hb : 1025+i ≤ b) :
    ∃ r w, Reaches sort (start xs b) ⟨.live 4,r,w⟩ (2051+5*i) ∧
      CountKeys xs i r ∧ Space xs 0 w.heap ∧ w.fuel+1025+i = b ∧ Bins xs i w.heap := by
  induction i with
  | zero => exact initialized xs hx b hb
  | succ i ih =>
    obtain ⟨r,w,h,k,space,f,bins⟩ := ih (by omega) (by omega)
    obtain ⟨r',w',go,k',f',heap⟩ := increment hx hi k (w := w) space bins (by omega)
    refine ⟨r',w',(h.chain go).weaken (by omega),k',?_,by omega,?_⟩
    · rw [heap,change]
      split
      · exact space.keep (by unfold slot; omega) _
      · exact (space.keep (by unfold slot; omega) _).keep (by unfold slot; omega) _
    · rw [heap]; exact change_bins hi hx bins

structure OuterKeys (xs : Array UInt8) (j n : Nat) (r : Regs) : Prop where
  len : r 1 = some (word xs.size)
  bins : r 2 = some (word (ptr xs))
  dst : r 63 = some (word (out xs))
  pos : r 64 = some (word n)
  index : r 65 = some (word j)

theorem counted (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (hb : 1026+xs.size ≤ b) :
    ∃ r w, Reaches sort (start xs b) ⟨.live 14,r,w⟩ (2053+5*xs.size) ∧
      OuterKeys xs 0 0 r ∧ Space xs xs.size w.heap ∧ w.fuel+1026+xs.size = b ∧
      Bins xs xs.size w.heap := by
  obtain ⟨r,w,h,k,space,f,bins⟩ := count_loop xs hx b xs.size (by omega) (by omega)
  let heap := {w.heap with top := out xs + xs.size}
  have reserve : w.heap.reserve (word xs.size).toNat = some heap := by
    rw [word_exact (by omega),Heap.reserve,space.right,Nat.add_zero,if_pos]
    unfold out ptr base
    omega
  let t := w.pay.grow xs.size heap
  have e : ∃ r', run sort true 2 ⟨.live 4,r,w⟩ = ⟨.live 14,r',t⟩ ∧ OuterKeys xs 0 0 r' := by
    have hf : w.fuel ≠ 0 := by omega
    have cmp' : (word xs.size).slt (word xs.size) = false :=
      (cmp _ _ (by omega) (by omega)).trans (decide_eq_false (Nat.lt_irrefl _))
    simp [run,step,sort,block,exec,finish,assign,put_get,k.index,k.len,Bin.eval,cmp',
      World.pay,hf,reserve,space.right]
    refine ⟨_,⟨rfl,?_⟩,?_⟩
    · rw [word_exact (by omega)]; rfl
    · constructor <;> simp [put_get,k.len,k.bins,word]
  obtain ⟨r',eq,key⟩ := e
  exact ⟨r',t,(h.chain ⟨2,Nat.le_refl _,eq⟩).weaken (by omega),key,
    ⟨space.left,rfl,space.source⟩,show w.fuel-1+1026+xs.size = b by omega,bins⟩

end Counting
end BufferCore
