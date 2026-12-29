import ExpressionCompiler.Memory

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev live (pc : Nat) (r : Regs) (w : World) : State := ⟨.live pc,r,w⟩

def Path (s t : State) : Prop := ∃ n, runAt writer true n s = t

theorem Path.refl (s) : Path s s := ⟨0,rfl⟩

theorem Path.single {s t} (h : tick writer true s = t) : Path s t := ⟨1,h⟩

theorem Path.trans {s t u} (h : Path s t) (k : Path t u) : Path s u := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,run_more ..⟩

structure Keys (xs : Array UInt8) (r : Regs) (i d p : Nat) : Prop where
  b : r 0 = some (word base)
  n : r 1 = some (word xs.size)
  a : r 2 = some (word (ptr xs))
  bad : r 9 = some (failureWord xs)
  pos : r 13 = some (word i)
  depth : r 14 = some (word d)
  pc : r 15 = some (word p)

theorem begin_run {xs : Array UInt8} (small : xs.size ≤ bound) (b) :
    ∃ r, Path (start xs b) (live 1 r (placed .compiler xs b)) ∧
      Keys xs r 0 0 (payload xs) := by
  obtain ⟨r,h,k⟩ := installed .compiler small b
  refine ⟨r,.single h,k.basePtr,k.len,k.result,k.fail,k.index,k.payload.1,?_⟩
  rw [payload,word,BitVec.ofNat_add]
  exact k.payload.2

theorem plus (i j) : word i + word j = word (i+j) := (BitVec.ofNat_add ..).symm

theorem previous (i) : word (i+1) - 1 = word i := by
  rw [←plus,show word 1 = 1 from rfl,BitVec.add_sub_cancel]

theorem value {n} (small : n ≤ 65536) : (word n).toNat = n := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem signed {n} (small : n ≤ 65536) : (word n).toInt = ↑n := by
  change (BitVec.ofInt 64 (↑n)).toInt = ↑n
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem lt {n m} (sn : n ≤ 65536) (sm : m ≤ 65536) (less : n < m) :
    (word n).slt (word m) = true := by
  rw [BitVec.slt_iff_toInt_lt,signed sn,signed sm];omega

theorem ge {n m} (sn : n ≤ 65536) (sm : m ≤ 65536) (more : m ≤ n) :
    (word n).slt (word m) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [BitVec.slt_iff_toInt_lt,signed sn,signed sm] at h;omega

theorem different {n m} (sn : n ≤ 65536) (sm : m ≤ 65536) (ne : n ≠ m) :
    word n ≠ word m := by
  intro eq
  apply ne
  rw [←value sn,eq,value sm]

def finishWord (p n : Nat) := word p * 4294967296 + word n

theorem extract {p n : Nat} {r : Regs} {w : World} {a : Bytes}
    (fit : p + n ≤ 65536) (sz : a.length = n) (content : region w.heap p a) :
    readBack ⟨.done (finishWord p n),r,w⟩ = some a := by
  have v : (finishWord p n).toNat = p * 4294967296 + n := by
    have e : finishWord p n = word (p * 4294967296 + n) := by
      unfold finishWord word; rw [BitVec.ofNat_add,BitVec.ofNat_mul];rfl
    rw [e,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have a₁ : (p*4294967296+n)/2^32 = p := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by decide : 0 < 4294967296),
      Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have a₂ : (p*4294967296+n)%2^32 = n := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have result := region_collect content n (by omega)
  rw [←sz,List.take_length] at result
  subst n
  simp only [readBack,v,a₁,a₂]
  simp [guard,show p*4294967296+a.length < 2^63 by omega,fit,
    show a.length ≤ 5242880 by omega,result]

def Returns (s : State) (ys : Bytes) :=
  ∃ t, Path s t ∧ t.world.fuel = 0 ∧ readBack t = some ys

theorem Returns.before {s t a} (p : Path s t) (ok : Returns t a) : Returns s a := by
  obtain ⟨u,k,f,e⟩ := ok
  exact ⟨u,p.trans k,f,e⟩

theorem error {xs r i d p pc} {w : World} {ys}
    (z : Buffer xs w.heap ys) (k : Keys xs r i d p) (paid : w.fuel = 0)
    (last : writer.blocks[pc]? = some ⟨[],.ret 9⟩) : Returns (live pc r w) bad := by
  have small := z.small
  refine ⟨⟨.done (failureWord xs),r,w.send (failureWord xs)⟩,.single ?_,paid,?_⟩
  · simp [tick,live,last,unitStep,finish,k.bad]
  exact extract (n := 1) (p := ptr xs) (by unfold ptr base;unfold bound at small;omega) rfl z.tag

end ExpressionCompiler
