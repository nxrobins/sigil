import CodecDecode.BlockStart
import CodecDecode.Stores
import CodecDecode.Checks

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem fours {P : Bytes → Prop} (nil : P [])
    (more : ∀ a v c d tail, P tail → P (a::v::c::d::tail))
    (short : ∀ xs, xs.length % 4 ≠ 0 → P xs) : ∀ xs, P xs
  | [] => nil
  | [a] => short _ (by simp)
  | [a,v] => short _ (by simp)
  | [a,v,c] => short _ (by simp)
  | a::v::c::d::tail => more a v c d tail (fours nil more short tail)

theorem blockLoop {xs : Array Byte} (hx : xs.size ≤ 5464) (multiple : xs.size % 4 = 0) (tail : Bytes)
    {i : Nat} {ys : Bytes} {r : Regs} {log : History}
    (k : BK r xs i ys.length) (len : tail.length % 4 = 0)
    (pos : i ≤ xs.size) (left : xs.toList.drop i = tail)
    (bound : 4*ys.length ≤ 3*i) :
    Route .decode xs (bc xs) 4 r ys log (Codec.Block.scan tail)
      (timeB tail.length) (priceB tail.length) (groups xs i ys log tail) := by
  induction tail using fours generalizing i ys r log with
  | short _ notFour => exact False.elim (notFour len)
  | nil =>
    have last : i = xs.size := by simp at left; omega
    rw [groups,Codec.Block.scan]
    exact ⟨by simp [Report.result,good],by simp [timeB,good],by simp [priceB,good],
      fun _ => endB hx (by unfold bc; omega) k last⟩
  | more a v c d tail ih =>
    obtain ⟨_,_,_,_,rest,eq⟩ := four_reads left
    simp only [List.length_cons] at len
    have div : tail.length % 4 = 0 := by omega
    have inPage : 1024+xs.size+bc xs ≤ 65536 := by unfold bc; omega
    have room : ys.length+3 < bc xs := by unfold bc; omega
    have fit : ys.length < bc xs := by omega
    have ticks : 21 ≤ timeB (tail.length+1+1+1+1) := by unfold timeB; omega
    have fuel : 5 ≤ priceB (tail.length+1+1+1+1) := by unfold priceB; omega
    rw [groups,Codec.Block.scan]
    dsimp only [List.length_cons]
    by_cases ha : index a = 64
    · rw [if_pos ha,if_pos ha]
      exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
        fun _ => badA hx k left fit ha⟩
    rw [if_neg ha,if_neg ha]
    by_cases hv : index v = 64
    · rw [if_pos hv,if_pos hv]
      exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
        fun _ => badB hx k left fit ha hv⟩
    rw [if_neg hv,if_neg hv]
    have pair := firstPair (cap := bc xs) (log := log) hx k left ha hv
    have sa := (symbol ha).1
    have sv := (symbol hv).1
    by_cases cp : c = 61
    · rw [if_pos cp,if_pos cp]
      by_cases dp : d = 61
      · rw [if_neg (not_not_intro dp)]
        have g := pair.thenGo (fun _ h => group1 h cp dp)
        by_cases e : tail = []
        · subst e
          simp only [List.length_nil] at eq
          rw [if_neg (not_not_intro rfl)]
          have endPos : i+4 = xs.size := by omega
          by_cases test : join (index a) (index v) 0 0/65536*65536 = join (index a) (index v) 0 0
          · rw [if_pos test,if_pos ⟨dp,rfl,test⟩]
            have q := g.thenGo (fun _ h => check1 hx endPos h sa sv (by decide) (by decide) test)
            have go := q.thenGo (fun _ h => store1 hx (by omega) (by omega) inPage
              (parts sa sv (by decide) (by decide)).1 h)
            exact onward go (fun _ h => ih (by simpa using h) div (by omega) rest
              (by simp; omega)) (by simp [Codec.Block.scan]) (by decide) (by decide)
          rw [if_neg test,if_neg (show ¬(_ ∧ _ ∧ _) from fun h => test h.2.2)]
          exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
            fun _ => g.reject (fun _ h => check4 hx endPos h sa sv (by decide) (by decide) fit test)⟩
        have more : i+4 < xs.size := by have := List.length_pos_iff.mpr e; omega
        rw [if_pos e,if_neg (show ¬(_ ∧ _ ∧ _) from fun h => e h.2.1)]
        exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
          fun _ => g.reject (fun _ h => trailing hx fit h (by decide) more)⟩
      rw [if_pos dp,if_neg (show ¬(_ ∧ _) from fun h => dp h.1)]
      exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
        fun _ => pair.reject (fun _ h => err17 fit h cp dp)⟩
    rw [if_neg cp,if_neg cp]
    by_cases hc : index c = 64
    · rw [if_pos hc,if_pos hc]
      exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
        fun _ => pair.reject (fun _ h => err18 fit h cp hc)⟩
    rw [if_neg hc,if_neg hc]
    have sc' := (symbol hc).1
    by_cases dp : d = 61
    · rw [if_pos dp,if_pos dp]
      have g := pair.thenGo (fun _ h => group2 h hc dp)
      by_cases e : tail = []
      · subst e
        simp only [List.length_nil] at eq
        rw [if_neg (not_not_intro rfl)]
        have endPos : i+4 = xs.size := by omega
        by_cases test : join (index a) (index v) (index c) 0/256*256 = join (index a) (index v) (index c) 0
        · rw [if_pos test,if_pos ⟨rfl,test⟩]
          have q := g.thenGo (fun _ h => check2 hx endPos h sa sv sc' (by decide) test)
          have go := q.thenGo (fun _ h => store2 hx (by omega) (by omega) inPage
            (parts sa sv sc' (by decide)).1 h)
          exact onward go (fun _ h => ih (by simpa using h) div (by omega) rest
            (by simp; omega)) (by simp [Codec.Block.scan]) (by decide) (by decide)
        rw [if_neg test,if_neg (show ¬(_ ∧ _) from fun h => test h.2)]
        exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
          fun _ => g.reject (fun _ h => check5 hx endPos h sa sv sc' (by decide) fit test)⟩
      have more : i+4 < xs.size := by have := List.length_pos_iff.mpr e; omega
      rw [if_pos e,if_neg (show ¬(_ ∧ _) from fun h => e h.1)]
      exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
        fun _ => g.reject (fun _ h => trailing hx fit h (by decide) more)⟩
    rw [if_neg dp,if_neg dp]
    by_cases hd : index d = 64
    · rw [if_pos hd,if_pos hd]
      exact ⟨rfl,by dsimp only [bad]; omega,by dsimp only [bad]; omega,
        fun _ => pair.reject (fun _ h => err23 fit h hc dp hd)⟩
    rw [if_neg hd,if_neg hd]
    have sd := (symbol hd).1
    have g := pair.thenGo (fun _ h => group3 h hc hd)
    have q := g.thenGo (fun _ h => check3 h sa sv sc' sd)
    have go := q.thenGo (fun _ h => store3 hx (by omega) room inPage (parts sa sv sc' sd).1 h)
    exact onward go (fun _ h => ih (by simpa using h) div (by omega) rest
      (by simp; omega)) (cons_map ys [_,_,_] _) (by unfold timeB; split <;> split <;> omega)
      (by unfold priceB; omega)

theorem blockRun {xs : Array Byte} (hx : xs.size ≤ 5464) :
    Prediction .decode xs 28692 6831 (forecastB xs) := by
  unfold forecastB
  by_cases len : xs.size/4*4 = xs.size
  · rw [if_pos len]
    let z := groups xs 0 [] (initLog xs (bc xs)) xs.toList
    have aux {r : Regs} (k : BK r xs 0 0) :
        Route .decode xs (bc xs) 4 r [] (initLog xs (bc xs))
          (Codec.Block.scan xs.toList) (timeB xs.size) (priceB xs.size) z := by
      simpa only [Array.length_toList,z] using blockLoop hx (by omega) xs.toList
        (ys := []) (log := initLog xs (bc xs)) k (by simp; omega) (by omega) (by simp) (by simp)
    obtain ⟨_,_,h⟩ := startB xs 0 hx len
    have p := aux h
    change Prediction _ _ _ _ (.prefix 3 0 z)
    refine ⟨?_,?_,?_,fun b => ?_⟩
    · change z.result = _
      simpa [Codec.Block.decode,len] using p.result
    · have t := p.count
      dsimp only [Report.prefix]
      unfold timeB at t
      split at t <;> omega
    · have f := p.price
      dsimp only [Report.prefix]
      unfold priceB at f
      omega
    obtain ⟨r,go,k⟩ := startB xs (b+z.fee) hx len
    simp only [Report.prefix,Nat.zero_add]
    exact before (f := 0) go ((aux k).run b)
  rw [if_neg len]
  exact ⟨by simp [bad,Report.result,Codec.Block.decode,len],by simp [bad],by simp [bad],
    fun b => shortB xs b hx len⟩

end Codec.Decoders
