import CsvRead.Steps

namespace CsvRead
set_option maxHeartbeats 2000000

variable {p n i k : Nat} {rs : Reads} {f : Frame} {mem : Memory} {x : UInt8}

theorem compare_byte (m : Memory) (r : Registers f p n i k rs) (val : f.locals 13 = ↑x.toNat)
    (t u : Nat) (low : 16 ≤ t) (high : 16 ≤ u)
    (sep : UInt8) :
    ∃ g, test m [.num sep.toNat,.set t,.get 13,.get t,.eq,.set u,.get u] f =
      some (decide (x = sep),g) ∧ Registers g p n i k rs ∧ g.locals 13 = ↑x.toNat := by
  obtain ⟨ptr,len,off,cut,stk,hist⟩ := r
  have bound : (sep.toNat : Int) < 9223372036854775808 := by have := sep.toNat_lt; omega
  have diff : 13 ≠ t := by omega
  simp [test,execute,doOp,Frame.push,Frame.assign,numeric,stk,hist,val,diff,bound]
  refine ⟨_,⟨?_,rfl⟩,?_,?_⟩
  · by_cases h : x = sep <;> simp [bit,h,Int.ofNat_inj,UInt8.toNat_inj]
  · constructor <;> simp [show 5 ≠ u by omega,show 5 ≠ t by omega,
      show 7 ≠ u by omega,show 7 ≠ t by omega,show 10 ≠ u by omega,show 10 ≠ t by omega,
      show 11 ≠ u by omega,show 11 ≠ t by omega,ptr,len,off,cut]
  · simp [show 13 ≠ u by omega,diff,val]

theorem save (m : Memory) (r : Registers f p n i k rs) :
    ∃ g, execute m mark f = some g ∧ Registers g p n i i rs := by
  obtain ⟨ptr,len,off,_,stk,hist⟩ := r
  simp [mark,execute,doOp,Frame.push,Frame.assign,stk]
  exact ⟨ptr,len,off,off,rfl,hist⟩

def hit (d : Reader) (x : UInt8) := x == d.sep || x == 13

def record (d : Reader) (n i k : Nat) (x : UInt8) :=
  if k = n ∧ hit d x then i else k

theorem on_yes {ops g} {c : Prop} [Decidable c]
    (h : test mem ops f = some (decide c,g)) (pos : c) (a b : Tree) :
    (Tree.test ops a b).run mem f = a.run mem g := by
  simp [Tree.run,h,pos]

theorem on_no {ops g} {c : Prop} [Decidable c]
    (h : test mem ops f = some (decide c,g)) (neg : ¬c) (a b : Tree) :
    (Tree.test ops a b).run mem f = b.run mem g := by
  simp [Tree.run,h,neg]

theorem new_cut (d : Reader) (r : Registers f p n i k rs) (base : p ≤ memoryLimit)
    (idx : i < fileLimit) (atByte : mem (p+i) = some x) :
    ∃ g, (update d).run mem f = some g ∧
      Registers g p n i (record d n i k x) ((p+i,x)::rs) := by
  obtain ⟨g,load,regs,val⟩ := read_byte r base idx atByte
  unfold update
  by_cases first : k = n
  · rw [on_yes load first]
    obtain ⟨a,t,u,h⟩ := compare_byte mem regs val 17 16 (by decide) (by decide) d.sep
    change test mem (separator d) g = _ at t
    by_cases lf : x = d.sep
    · rw [on_yes t lf, show record d n i k x = i by simp [record,first,hit,lf]]
      exact save mem u
    rw [on_no t lf]
    obtain ⟨b,t',u',_⟩ := compare_byte mem u h 19 18 (by decide) (by decide) 13
    change test mem carriage a = _ at t'
    by_cases cr : x = 13
    · rw [on_yes t' cr, show record d n i k x = i by simp [record,first,hit,cr]]
      exact save mem u'
    · rw [on_no t' cr, show record d n i k x = k by simp [record,hit,lf,cr]]
      exact ⟨b,rfl,u'⟩
  · rw [on_no load first, show record d n i k x = k by simp [record,first]]
    exact ⟨g,rfl,regs⟩

theorem out_of_fuel (d m) (r : Registers f p n i k rs) :
    tick d m f 0 = some (.refused rs) := by
  obtain ⟨g,h,r',_⟩ := compare_index m r
  simp [tick,h,r'.touched]

theorem final_tick (d m b) (r : Registers f p n n k rs) (base : p ≤ memoryLimit)
    (size : k ≤ fileLimit) : tick d m f (b+1) = some (.done (packed p k) rs) := by
  obtain ⟨g,h,r',exit⟩ := compare_index m r
  simp [tick,h,exit,output r' base size]

theorem iteration (d b) (r : Registers f p n i k rs) (base : p ≤ memoryLimit)
    (size : n ≤ fileLimit) (idx : i < n) (atByte : mem (p+i) = some x) :
    ∃ g, tick d mem f (b+1) = some (.next g) ∧
      Registers g p n (i+1) (record d n i k x) ((p+i,x)::rs) := by
  have lim := Nat.lt_of_lt_of_le idx size
  obtain ⟨g,h,r',exit⟩ := compare_index mem r
  obtain ⟨a,body,v⟩ := new_cut d r' base lim atByte
  obtain ⟨q,step,z⟩ := inc mem v lim
  exact ⟨q,by simp [tick,h,exit,Nat.not_le.mpr idx,body,step],z⟩

end CsvRead
