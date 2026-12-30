import BufferCore.Budget
import BufferCore.Programs

namespace BufferCore

def Reaches (p : Program) (s t : State) (n : Nat) : Prop :=
  ∃ k ≤ n, run p true k s = t

theorem Reaches.chain {p s t u i j} (h : Reaches p s t i) (g : Reaches p t u j) :
    Reaches p s u (i+j) := by
  obtain ⟨m,hm,rfl⟩ := h
  obtain ⟨n,hn,rfl⟩ := g
  exact ⟨m+n,by omega,compose ..⟩

theorem Reaches.weaken {p s t i j} (h : Reaches p s t i) (le : i ≤ j) :
    Reaches p s t j := by
  obtain ⟨k,hk,rfl⟩ := h
  exact ⟨k,by omega,rfl⟩

theorem Reaches.done {p s t i j v} (h : Reaches p s t i) (endAt : t.phase = .done v)
    (le : i ≤ j) : run p true j s = t := by
  obtain ⟨k,hk,h⟩ := h
  rw [show j = k + (j-k) by omega,compose,h,stable (by simp [step,endAt])]

theorem one {p s t} (h : step p true s = t) : Reaches p s t 1 := ⟨1,by decide,h⟩

def packed (ptr n : Nat) := word ptr * 4294967296 + word n

theorem word_exact {n : Nat} (h : n ≤ 65536) : (word n).toNat = n := by
  simp only [word,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem add_word (i j : Nat) : word i + word j = word (i+j) :=
  (BitVec.ofNat_add i j).symm

theorem sub_word (i j : Nat) (le : j ≤ i) : word i - word j = word (i-j) := by
  have h := add_word (i-j) j
  rw [Nat.sub_add_cancel le] at h
  rw [← h,BitVec.add_sub_cancel]

theorem signed (i : Nat) (hi : i ≤ 65536) : (word i).toInt = i := by
  rw [BitVec.toInt_eq_toNat_cond,word_exact hi,if_pos (by omega)]

theorem cmp (i j : Nat) (hi : i ≤ 65536) (hj : j ≤ 65536) :
    (word i).slt (word j) = decide (i < j) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.slt_iff_toInt_lt,signed i hi,signed j hj]

theorem byte (v : UInt8) : UInt8.ofNat (word v.toNat).toNat = v := by
  rw [word_exact (by have := v.toNat_lt; omega),UInt8.ofNat_toNat]

theorem packed_exact {ptr n : Nat} (hp : ptr ≤ 65536) (hn : n ≤ 4096) :
    (packed ptr n).toNat = 4294967296*ptr + n := by
  have hn' : n ≤ 65536 := by omega
  have hm : (4294967296 : Word).toNat = 4294967296 := rfl
  rw [packed,BitVec.toNat_add,BitVec.toNat_mul,word_exact hp,word_exact hn',hm,
    Nat.mul_comm ptr 4294967296]
  omega

def Region (h : Heap) (ptr : Nat) (ys : Array UInt8) : Prop :=
  h.floor ≤ ptr ∧ h.top = ptr + ys.size ∧
    ∀ i, i < ys.size → h.cells (ptr+i) = ys[i]?

def Finished (ptr spare : Nat) (ys : Array UInt8) (t : State) : Prop :=
  t.phase = .done (packed ptr ys.size) ∧ t.world.fuel = spare ∧ Region t.world.heap ptr ys

def Funded (p : Program) (xs ys : Array UInt8) (ptr cost clock : Nat) : Prop :=
  ∀ spare, ∃ t, Reaches p (start xs (cost+spare)) t clock ∧ Finished ptr spare ys t

def slice (h : Heap) (p n : Nat) : Option (Array UInt8) := do
  if n = 0 then return #[]
  guard (n ≤ 5242880 ∧ p+n ≤ 65536)
  guard (∀ i : Fin n, (h.read (p+i.val)).isSome)
  return Array.ofFn (fun i : Fin n => (h.read (p+i.val)).getD 0)

def output (h : Heap) (v : Word) : Option (Array UInt8) :=
  if v.toNat < 2^63 then slice h (v.toNat / 2^32) (v.toNat % 2^32) else none

theorem reject_negative (h : Heap) (v : Word) (neg : 2^63 ≤ v.toNat) : output h v = none :=
  if_neg (Nat.not_lt.mpr neg)

theorem returned {xs ys : Array UInt8} {t : State} {b spare ptr : Nat}
    (safe : Protected xs b t.world) (endAt : Finished ptr spare ys t) (hn : ys.size ≤ 4096) :
    output t.world.heap (packed ptr ys.size) = some ys := by
  obtain ⟨_,_,floor,top,values⟩ := endAt
  have limit := safe.limit
  have startAt := safe.floor
  have exactWord := packed_exact (ptr := ptr) (by omega) hn
  have n : (packed ptr ys.size).toNat % 2^32 = ys.size := by omega
  have p : (packed ptr ys.size).toNat / 2^32 = ptr := by omega
  have cap : (packed ptr ys.size).toNat < 2^63 ∧ ys.size ≤ 5242880 ∧ ptr+ys.size ≤ 65536 := by omega
  have read (i : Fin ys.size) : t.world.heap.read (ptr+i.val) = some ys[i.val] := by
    rw [Heap.read,if_pos (by omega),values i.val i.isLt,Array.getElem?_eq_getElem i.isLt]
  have init : ∀ i : Fin ys.size, (t.world.heap.read (ptr+i.val)).isSome := by
    intro i
    rw [read]
    rfl
  rw [output,if_pos cap.1,n,p]
  by_cases hz : ys.size = 0
  · have := Array.eq_empty_of_size_eq_zero hz
    simp [this,slice]
  · simp [slice,hz,guard,cap.2,init]
    apply Array.ext
    · simp
    · intro i hi hj
      simp [show t.world.heap.read (ptr+i) = some ys[i] from read ⟨i,hj⟩]

def Correct (p : Program) (xs ys : Array UInt8) (ptr cost clock : Nat) : Prop :=
  ∀ b : Nat,
    (∀ k, let t := run p true k (start xs b)
          run p.meter false k (start xs b) = t ∧ Legal xs b t.world ∧
          Protected xs b t.world ∧ t.phase ≠ .invalid ∧ t.phase ≠ .noSpace) ∧
    ∀ k ≥ clock, let t := run p true k (start xs b)
                 if cost ≤ b then
                   Finished ptr (b-cost) ys t ∧ output t.world.heap (packed ptr ys.size) = some ys
                 else t.phase = .refused ∧ t.world.fuel = 0 ∧
                   t.world.log = .refused :: strip (cost-b) (run p true k (start xs cost)).world.log

theorem correct {p xs ys ptr cost clock}
    (hx : xs.size ≤ 4096) (hy : ys.size ≤ 4096)
    (f : Funded p xs ys ptr cost clock) : Correct p xs ys ptr cost clock := by
  intro b
  have yes (i k : Nat) (hi : cost ≤ i) (hk : clock ≤ k) :
      Finished ptr (i-cost) ys (run p true k (start xs i)) := by
    obtain ⟨t,reach,finished⟩ := f (i-cost)
    rw [Nat.add_sub_of_le hi] at reach
    rw [reach.done finished.1 hk]
    exact finished
  have no (k : Nat) (low : b < cost) (hk : clock ≤ k) :=
    refusal (p := p) (xs := xs) (clock := k) low
      ((yes cost k (Nat.le_refl _) hk).2.1.trans (Nat.sub_self _))
  constructor
  · intro k
    have legal := prefixes p true xs b k
    refine ⟨meter_agrees ..,legal,protected_world hx legal,?_⟩
    have endPhase : let t := run p true (k+clock) (start xs b)
                    t.phase = .done (packed ptr ys.size) ∨ t.phase = .refused := by
      by_cases h : cost ≤ b
      · exact .inl (yes b _ h (by omega)).1
      · exact .inr (no _ (by omega) (by omega)).1
    dsimp only at endPhase ⊢
    rw [compose] at endPhase
    constructor <;> intro bad <;>
      rw [stable (by simp [step,bad]),bad] at endPhase <;> simp at endPhase
  · intro k hk
    dsimp only
    split
    · rename_i hi
      have fin := yes b k hi hk
      exact ⟨fin,returned (protected_world hx (prefixes ..)) fin hy⟩
    · exact no k (by omega) hk

end BufferCore
