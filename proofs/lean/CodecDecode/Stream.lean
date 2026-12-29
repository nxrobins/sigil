import CodecDecode.Schedule
import CodecDecode.Start
import CodecDecode.Valid
import CodecDecode.Invalid

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem recvLoop {xs : Array Byte} (hx : xs.size ≤ 5464) (tail : Bytes)
    {i c d : Nat} {ys : Bytes} {r : Regs} {log : History}
    (k : SK r xs i ys.length c d) (bits : Bits i ys.length c d)
    (pos : i ≤ xs.size) (left : xs.toList.drop i = tail) :
    Route .streamDecode xs (sc xs) 1 r ys log (Stream.recv c d tail)
      (11*tail.length+3) (2*tail.length+1) (stream xs i c d ys log tail) := by
  induction tail generalizing i c d ys r log with
  | nil =>
    have endPos : i = xs.size := by simp at left; omega
    have small : d ≤ 64 := by unfold Bits at bits; omega
    have room : ys.length < sc xs := by unfold sc; unfold Bits at bits; omega
    rw [stream,Stream.recv]
    by_cases fin : d > 1
    · rw [if_pos fin,if_pos fin]
      refine ⟨rfl,by simp [bad],by simp [bad],fun b => ⟨room,?_⟩⟩
      dsimp only [bad,terminal]
      dw [k.pos,k.len,k.scale,k.err]
    rw [if_neg fin,if_neg fin]
    refine ⟨by simp [good,Report.result],by simp [good],by simp [good],fun b => ⟨room,?_⟩⟩
    dsimp only [good,terminal]
    dw [k.pos,k.len,k.scale,k.dst,k.off]
  | cons x tail ih =>
    have read := get left
    have rest := next left
    have hi := (Array.getElem_of_getElem? read).choose
    have space : ys.length < sc xs := by unfold sc; unfold Bits at bits; omega
    have small : c ≤ 64 ∧ d ≤ 64 := by unfold Bits at bits; omega
    rw [stream,Stream.recv,List.length_cons]
    dsimp only
    by_cases p : x = 61
    · subst x
      rw [if_pos rfl,if_pos rfl]
      by_cases nc : c > 0
      · rw [if_pos nc,if_pos nc]
        exact ⟨rfl,by simp only [bad]; omega,by simp only [bad]; omega,
          fun _ => stopped hx space k read rfl nc small.1⟩
      rw [if_neg nc,if_neg nc]
      have zero : c = 0 := by omega
      subst c
      by_cases q : d = 16
      · subst d
        rw [if_pos rfl,if_pos rfl]
        exact onward (fun b => pad16 (b := b) hx read k)
          (fun _ h => ih h (by unfold Bits at *; omega) hi rest) rfl (by omega) (by omega)
      rw [if_neg q,if_neg q]
      by_cases f : d = 4
      · subst d
        rw [if_pos rfl,if_pos (.inl rfl)]
        exact onward (fun b => pad4 (b := b) hx read k)
          (fun _ h => ih h (by unfold Bits at *; omega) hi rest) rfl (by omega) (by omega)
      rw [if_neg f]
      by_cases e : d = 2
      · subst d
        rw [if_pos rfl,if_pos (.inr rfl)]
        exact onward (fun b => pad2 (b := b) hx read k)
          (fun _ h => ih h (by unfold Bits at *; omega) hi rest) rfl (by omega) (by omega)
      rw [if_neg e,if_neg (not_or_intro f e)]
      exact ⟨rfl,by simp only [bad]; omega,by simp only [bad]; omega,
        fun _ => wrongPad hx space k read rfl rfl small.2 q f e⟩
    rw [if_neg p,if_neg p]
    by_cases z : d = 0
    · rw [if_pos z,if_pos (.inl z)]
      exact ⟨rfl,by simp only [bad]; omega,by simp only [bad]; omega,
        fun _ => afterEnd hx space k read p z⟩
    rw [if_neg z]
    by_cases e : d = 2
    · rw [if_pos e,if_pos (.inr e)]
      exact ⟨rfl,by simp only [bad]; omega,by simp only [bad]; omega,
        fun _ => afterPad hx space k read p e⟩
    rw [if_neg e,if_neg (not_or_intro z e)]
    rw [(octets x).1]
    by_cases v : index x = 64
    · rw [if_pos v,if_pos v]
      exact ⟨rfl,by simp only [bad]; omega,by simp only [bad]; omega,
        fun _ => invalidCode hx space k read p small.2 z e v⟩
    rw [if_neg v,if_neg v]
    have lt := (symbol v).1
    by_cases one : d = 1
    · have zero : c = 0 := by unfold Bits at bits; omega
      subst c d
      simp only [↓reduceIte,Nat.zero_mul,Nat.zero_add]
      exact onward (fun b => initial (b := b) hx read k v)
        (fun _ h => ih h (by unfold Bits at *; omega) hi rest) rfl (by omega) (by omega)
    rw [if_neg one,if_neg one]
    have scale : d = 64 ∨ d = 16 ∨ d = 4 := by unfold Bits at bits; omega
    have room : ys.length+1 < sc xs := by unfold sc; unfold Bits at bits; omega
    have page : 1024+xs.size+sc xs ≤ 65536 := by unfold sc; omega
    have sm : c < d := by unfold Bits at bits; omega
    exact onward (fun b => octet (b := b) hx read room page k v sm scale)
      (fun _ h => ih (by simpa using h) (by simpa using shift bits scale lt) hi rest) (cons_map ys [_] _) (by omega) (by omega)

theorem streamRun {xs : Array Byte} (hx : xs.size ≤ 5464) :
    Prediction .streamDecode xs 60109 10929 (forecastS xs) := by
  let z := stream xs 0 0 1 [] (initLog xs (sc xs)) xs.toList
  have aux {r : Regs} (k : SK r xs 0 0 0 1) :
      Route .streamDecode xs (sc xs) 1 r [] (initLog xs (sc xs))
        (Stream.decode xs.toList) (11*xs.size+3) (2*xs.size+1) z := by
    simpa only [Array.length_toList,z,Stream.decode] using recvLoop hx xs.toList (ys := []) (log := initLog xs (sc xs))
      k (by simp [Bits]) (by omega) (by simp)
  obtain ⟨_,_,h⟩ := startS xs 0 hx
  have p := aux h
  change Prediction _ _ _ _ (.prefix 1 0 z)
  refine ⟨?_,?_,?_,fun b => ?_⟩
  · rw [decoders]; change z.result = _; simpa using p.result
  · have := p.count; dsimp only [Report.prefix]; omega
  · have := p.price; dsimp only [Report.prefix]; omega
  obtain ⟨r,go,k⟩ := startS xs (b+z.fee) hx
  simp only [Report.prefix,Nat.zero_add]
  exact before (f := 0) go ((aux k).run b)

end Codec.Decoders
