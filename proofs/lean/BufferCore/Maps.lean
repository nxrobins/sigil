import BufferCore.Contract

namespace BufferCore

inductive Transform where
  | backwards | uppercase
deriving DecidableEq, Repr

namespace Transform

def code : Transform → Program
  | .backwards => reverse
  | .uppercase => upper

def ascii (v : UInt8) : UInt8 :=
  if 97 ≤ v.toNat ∧ v.toNat ≤ 122 then UInt8.ofNat (v.toNat - 32) else v

def spec (a : Transform) (xs : Array UInt8) : Array UInt8 :=
  match a with
  | .backwards => xs.reverse
  | .uppercase => xs.map ascii

theorem length (a : Transform) (xs : Array UInt8) : (spec a xs).size = xs.size := by
  cases a <;> simp [spec]

def ptr (xs : Array UInt8) := base + xs.size

structure Keys (xs : Array UInt8) (i : Nat) (r : Regs) : Prop where
  input : r 0 = some (word base)
  len : r 1 = some (word xs.size)
  out : r 2 = some (word (ptr xs))
  idx : r 3 = some (word i)

structure Ready (xs : Array UInt8) (h : Heap) : Prop where
  left : h.floor = ptr xs
  right : h.top = ptr xs + xs.size
  source : ∀ i, i < xs.size → h.cells (base+i) = xs[i]?

theorem Ready.read {xs h} (ok : Ready xs h) {j : Nat} (hj : j < xs.size) :
    h.read (base+j) = some xs[j] := by
  have e := ok.right
  unfold ptr at e
  rw [Heap.read,if_pos (by omega),ok.source j hj,Array.getElem?_eq_getElem hj]

theorem Ready.write {xs h} (ok : Ready xs h) {i : Nat} (hi : i < xs.size) :
    h.writable (ptr xs+i) := by
  rw [Heap.writable,ok.left,ok.right]
  omega

theorem Ready.store {xs h} (ok : Ready xs h) (i : Nat) (v : UInt8) :
    Ready xs (h.write (ptr xs+i) v) := by
  refine ⟨ok.left,ok.right,fun j hj => ?_⟩
  rw [write_frame (by unfold ptr; omega),ok.source j hj]

theorem put_get (r : Regs) (i j : Nat) (v : Word) :
    put r i v j = if j = i then some v else r j := rfl

def boot (xs : Array UInt8) (b : Nat) : World :=
  ⟨{Heap.start xs with top := ptr xs + xs.size},b,[.alloc (ptr xs) xs.size]⟩

theorem beginAt (a : Transform) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    ∃ r, Keys xs 0 r ∧ Ready xs (boot xs b).heap ∧
      Reaches a.code (start xs b) ⟨.live 1,r,boot xs b⟩ 1 := by
  refine ⟨put (put (args xs) 2 (word (ptr xs))) 3 0,⟨rfl,rfl,rfl,rfl⟩,?_,one ?_⟩
  · refine ⟨rfl,rfl,fun j _ => ?_⟩
    simp [boot,Heap.start,Nat.not_lt.mpr (Nat.le_add_right base j)]
  · have reserve : (Heap.start xs).reserve (word xs.size).toNat =
        some {Heap.start xs with top := ptr xs + xs.size} := by
      rw [word_exact (by omega),Heap.reserve,if_pos (by simp [Heap.start,base]; omega)]
      rfl
    have len : args xs 1 = some (word xs.size) := rfl
    cases a <;> simp [step,code,upper,reverse,block,exec,finish,start,World.start,len,
      reserve,assign] <;> rw [word_exact (by omega)] <;> exact ⟨rfl,rfl⟩

theorem header (a : Transform) {xs i r} (hx : xs.size ≤ 4096) (hi : i ≤ xs.size)
    (h : Keys xs i r) (w : World) (hf : w.fuel ≠ 0) :
    let v : Word := if i < xs.size then 1 else 0
    Reaches a.code ⟨.live 1,r,w⟩
      ⟨.live (if i < xs.size then 2 else 3),put r 4 v,w.pay⟩ 1 := by
  have cmp' := cmp i xs.size (by omega) (by omega)
  apply one
  cases a <;> by_cases cond : i < xs.size <;>
    simp [step,code,upper,reverse,block,exec,finish,assign,h.idx,h.len,
      Bin.eval,cmp',hf,put_get,cond]


theorem nextWord (i : Nat) : word i + 1#64 = word (i+1) := add_word _ _

theorem toPtr {xs : Array UInt8} {i : Nat} (hx : xs.size ≤ 4096) (hi : i < xs.size) :
    (word (ptr xs) + word i).toNat = ptr xs+i := by
  rw [add_word,word_exact (by unfold ptr base; omega)]

theorem rev_body {xs i r w} (hx : xs.size ≤ 4096) (hi : i < xs.size)
    (keys : Keys xs i r) (ready : Ready xs w.heap) :
    let j := xs.size - 1 - i
    let v := xs[j]'(by unfold j; omega)
    ∃ r', step reverse true ⟨.live 2,r,w⟩ =
      ⟨.live 1,r',(w.load (base+j) v).store (ptr xs+i) v⟩ ∧ Keys xs (i+1) r' := by
  intro j v
  have hj : j < xs.size := by unfold j; omega
  have source : (word base + word xs.size - 1#64 - word i).toNat = base+j := by
    rw [add_word,show 1#64 = word 1 by rfl,sub_word _ _ (by omega),
      sub_word _ _ (by omega),word_exact (by unfold base; omega)]
    unfold j
    omega
  have load : w.heap.read (base+j) = some v := ready.read hj
  have store := ready.write hi
  simp [step,reverse,block,exec,finish,assign,put_get,keys.input,keys.len,keys.idx,
    -BitVec.toNat_add,-BitVec.toNat_sub,keys.out,Bin.eval,source,load,toPtr hx hi,byte,World.load,store,nextWord]
  constructor <;> simp [put_get,keys.input,keys.len,keys.out]


theorem upper_body {xs i r w} (hx : xs.size ≤ 4096) (hi : i < xs.size)
    (keys : Keys xs i r) (ready : Ready xs w.heap) :
    let v := xs[i]
    ∃ r', Reaches upper ⟨.live 2,r,w⟩
      ⟨.live 1,r',(w.load (base+i) v).store (ptr xs+i) (ascii v)⟩ 4 ∧ Keys xs (i+1) r' := by
  intro v
  have small := v.toNat_lt
  have source : (word base + word i).toNat = base+i := by
    rw [add_word,word_exact (by unfold base; omega)]
  have load : w.heap.read (base+i) = some v := ready.read hi
  have store := ready.write hi
  have lo : (word v.toNat).slt 97#64 = decide (v.toNat < 97) := cmp _ 97 (by omega) (by decide)
  have high : (122#64).slt (word v.toNat) = decide (122 < v.toNat) := cmp 122 _ (by decide) (by omega)
  by_cases l : v.toNat < 97
  · have ident : ascii v = v := if_neg (by omega)
    suffices ∃ r', run upper true 3 ⟨.live 2,r,w⟩ =
        ⟨.live 1,r',(w.load (base+i) v).store (ptr xs+i) (ascii v)⟩ ∧ Keys xs (i+1) r' by
      obtain ⟨r',eq,k⟩ := this
      exact ⟨r',⟨3,by decide,eq⟩,k⟩
    simp [run,step,upper,block,exec,finish,assign,put_get,keys.input,keys.idx,keys.out,
      Bin.eval,source,load,toPtr hx hi,byte,World.load,store,nextWord,lo,l,ident,
      -BitVec.toNat_add]
    constructor <;> simp [put_get,keys.input,keys.len,keys.out]
  suffices ∃ r', run upper true 4 ⟨.live 2,r,w⟩ =
      ⟨.live 1,r',(w.load (base+i) v).store (ptr xs+i) (ascii v)⟩ ∧ Keys xs (i+1) r' by
    obtain ⟨r',eq,k⟩ := this
    exact ⟨r',⟨4,by decide,eq⟩,k⟩
  by_cases h : 122 < v.toNat
  · have ident : ascii v = v := if_neg (by omega)
    simp [run,step,upper,block,exec,finish,assign,put_get,keys.input,keys.idx,keys.out,
      Bin.eval,source,load,toPtr hx hi,byte,World.load,store,nextWord,lo,l,high,h,ident,
      -BitVec.toNat_add]
    constructor <;> simp [put_get,keys.input,keys.len,keys.out]
  · have changeByte : UInt8.ofNat (word v.toNat - 32#64).toNat = ascii v := by
      rw [show 32#64 = word 32 by rfl,sub_word _ _ (by omega),word_exact (by omega),
        ascii,if_pos (by omega)]
    simp [run,step,upper,block,exec,finish,assign,put_get,keys.input,keys.idx,keys.out,
      Bin.eval,source,load,toPtr hx hi,changeByte,World.load,store,nextWord,lo,l,high,h,
      -BitVec.toNat_add,-BitVec.toNat_sub]
    constructor <;> simp [put_get,keys.input,keys.len,keys.out]


theorem body (a : Transform) {xs i r w} (hx : xs.size ≤ 4096) (hi : i < xs.size)
    (keys : Keys xs i r) (ready : Ready xs w.heap) :
    ∃ r' w' v, Reaches a.code ⟨.live 2,r,w⟩ ⟨.live 1,r',w'⟩ 4 ∧
      Keys xs (i+1) r' ∧ w'.fuel = w.fuel ∧ w'.heap = w.heap.write (ptr xs+i) v ∧
      some v = (spec a xs)[i]? := by
  cases a with
  | backwards =>
    obtain ⟨r',eq,k⟩ := rev_body hx hi keys ready
    refine ⟨r',_,_,(one eq).weaken (by decide),k,rfl,rfl,?_⟩
    simp [spec,hi]
  | uppercase =>
    obtain ⟨r',reach,k⟩ := upper_body hx hi keys ready
    exact ⟨r',_,_,reach,k,rfl,rfl,by simp [spec,hi]⟩

theorem loop (a : Transform) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b i : Nat) (hi : i ≤ xs.size) (hb : i ≤ b) :
    ∃ r w, Reaches a.code (start xs b) ⟨.live 1,r,w⟩ (1+5*i) ∧
      Keys xs i r ∧ Ready xs w.heap ∧ w.fuel = b-i ∧
      ∀ j < i, w.heap.cells (ptr xs+j) = (spec a xs)[j]? := by
  induction i with
  | zero =>
    obtain ⟨r,k,ready,reach⟩ := beginAt a xs hx b
    exact ⟨r,_,reach,k,ready,rfl,by intros; omega⟩
  | succ i ih =>
    obtain ⟨r,w,reach,k,ready,f,values⟩ := ih (by omega) (by omega)
    have charge := header a hx (by omega) k w (by omega)
    simp only [if_pos (show i < xs.size by omega)] at charge
    have next : Keys xs i (put r 4 1) := ⟨k.input,k.len,k.out,k.idx⟩
    obtain ⟨r',w',v,go,k',f',heap,val⟩ :=
      body a (w := w.pay) hx (by omega) next ready
    refine ⟨r',w',((reach.chain charge).chain go).weaken (by omega),k',?_,?_,?_⟩
    · rw [heap]; exact ready.store i v
    · rw [f',World.pay]; dsimp; omega
    · intro j hj
      rw [heap]
      by_cases eq : j = i
      · subst j
        rw [Heap.write]
        simpa using val
      · rw [write_frame (by omega)]; exact values j (by omega)

theorem arrive (a : Transform) {xs r} (k : Keys xs xs.size r) (w : World) :
    let v := packed (ptr xs) xs.size
    ∃ r', step a.code true ⟨.live 3,r,w⟩ = ⟨.done v,r',w.send v⟩ := by
  cases a <;> simp [step,code,upper,reverse,block,exec,finish,assign,k.out,k.len,
    put_get,Bin.eval,packed]

theorem funded (a : Transform) (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    Funded a.code xs (spec a xs) (ptr xs) (xs.size+1) (5*xs.size+3) := by
  intro spare
  obtain ⟨r,w,reach,k,ready,f,values⟩ :=
    loop a xs hx (xs.size+1+spare) xs.size (by omega) (by omega)
  have charge := header a hx (Nat.le_refl _) k w (by omega)
  simp only [if_neg (Nat.lt_irrefl xs.size)] at charge
  have next : Keys xs xs.size (put r 4 0) := ⟨k.input,k.len,k.out,k.idx⟩
  obtain ⟨r',eq⟩ := arrive a next w.pay
  refine ⟨_,((reach.chain charge).chain (one eq)).weaken (by omega),?_⟩
  unfold Finished Region
  rw [length]
  exact ⟨rfl,show w.fuel-1 = spare by omega,Nat.le_of_eq ready.left,ready.right,values⟩

theorem verified (a : Transform) (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    Correct a.code xs (spec a xs) (ptr xs) (xs.size+1) (5*xs.size+3) :=
  correct hx (by rw [length]; exact hx) (funded a xs hx)

end Transform

end BufferCore
