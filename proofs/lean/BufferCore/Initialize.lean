import BufferCore.Bins

namespace BufferCore
namespace Counting
open Transform

structure ZeroKeys (xs : Array UInt8) (i : Nat) (r : Regs) : Prop where
  input : r 0 = some (word base)
  len : r 1 = some (word xs.size)
  bins : r 2 = some (word (ptr xs))
  index : r 4 = some (word i)

structure CountKeys (xs : Array UInt8) (i : Nat) (r : Regs) : Prop where
  input : r 0 = some (word base)
  len : r 1 = some (word xs.size)
  bins : r 2 = some (word (ptr xs))
  index : r 11 = some (word i)

theorem allocate (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    ∃ r w, Reaches sort (start xs b) ⟨.live 1,r,w⟩ 1 ∧ ZeroKeys xs 0 r ∧
      Space xs 0 w.heap ∧ w.fuel = b := by
  let w := (World.start xs b).grow 1024 {Heap.start xs with top := out xs}
  refine ⟨put (put (put (args xs) 3 1024) 2 (word (ptr xs))) 4 0,w,one ?_,
    ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,?_⟩,rfl⟩
  · have reserve : (Heap.start xs).reserve 1024 = some {Heap.start xs with top := out xs} := by
      rw [Heap.reserve,if_pos (by simp [Heap.start,base]; omega)]
      rfl
    simp [step,sort,block,exec,finish,assign,start,put_get,World.start,reserve]
    exact ⟨rfl,rfl⟩
  · intro i _
    simp [w,World.grow,Heap.start,Nat.not_lt.mpr (Nat.le_add_right base i)]

theorem zero_step {xs i r w} (hx : xs.size ≤ 4096) (k : ZeroKeys xs i r)
    (ok : Space xs 0 w.heap) (hi : i < 1024) (hf : w.fuel ≠ 0) :
    ∃ r', run sort true 2 ⟨.live 1,r,w⟩ =
      ⟨.live 1,r',w.pay.store (ptr xs+i) 0⟩ ∧ ZeroKeys xs (i+1) r' := by
  have test : (word i).slt 1024#64 = true := (cmp i 1024 (by omega) (by decide)).trans
    (decide_eq_true hi)
  have addr : (word (ptr xs) + word i).toNat = ptr xs+i := by
    rw [add_word,word_exact (by unfold ptr base; omega)]
  have store := ok.write (show ptr xs ≤ ptr xs+i by omega) (by unfold out; omega)
  simp [run,step,sort,block,exec,finish,assign,put_get,k.index,k.bins,Bin.eval,
    test,hf,addr,store,nextWord,World.pay,-BitVec.toNat_add]
  constructor <;> simp [put_get,k.input,k.len,k.bins]

theorem zero_loop (xs : Array UInt8) (hx : xs.size ≤ 4096) (b i : Nat)
    (hi : i ≤ 1024) (hb : i ≤ b) :
    ∃ r w, Reaches sort (start xs b) ⟨.live 1,r,w⟩ (1+2*i) ∧
      ZeroKeys xs i r ∧ Space xs 0 w.heap ∧ w.fuel+i = b ∧
      ∀ j < i, w.heap.cells (ptr xs+j) = some 0 := by
  induction i with
  | zero =>
    obtain ⟨r,w,h,k,ok,f⟩ := allocate xs hx b
    exact ⟨r,w,h,k,ok,f,by intros; omega⟩
  | succ i ih =>
    obtain ⟨r,w,h,k,ok,f,vals⟩ := ih (by omega) (by omega)
    obtain ⟨r',e,k'⟩ := zero_step hx k (w := w) ok hi (by omega)
    refine ⟨r',_,(h.chain ⟨2,Nat.le_refl 2,e⟩).weaken (by omega),k',ok.keep (by omega) _,
      show w.fuel-1+(i+1) = b by omega,?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j; simp [World.store,Heap.write]
    · simp [World.store,World.pay,Heap.write,eq,vals j (by omega)]

theorem initialized (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (hb : 1025 ≤ b) :
    ∃ r w, Reaches sort (start xs b) ⟨.live 4,r,w⟩ 2051 ∧
      CountKeys xs 0 r ∧ Space xs 0 w.heap ∧ w.fuel+1025 = b ∧ Bins xs 0 w.heap := by
  obtain ⟨r,w,h,k,ok,f,vals⟩ := zero_loop xs hx b 1024 (by decide) (by omega)
  have stop : ∃ r', run sort true 2 ⟨.live 1,r,w⟩ = ⟨.live 4,r',w.pay⟩ ∧ CountKeys xs 0 r' := by
    have test : (word 1024).slt 1024#64 = false := by decide
    have hf : w.fuel ≠ 0 := by omega
    simp [run,step,sort,block,exec,finish,assign,put_get,k.index,Bin.eval,test,hf]
    constructor <;> simp [put_get,k.input,k.len,k.bins,word]
  obtain ⟨r',eq,k'⟩ := stop
  refine ⟨r',w.pay,h.chain ⟨2,Nat.le_refl 2,eq⟩,k',ok,show w.fuel-1+1025 = b by omega,?_⟩
  intro j hj i hi
  rw [slot,Nat.add_assoc]
  change w.heap.cells _ = _
  rw [vals _ (by omega)]
  simp [digit,freq]

end Counting
end BufferCore
