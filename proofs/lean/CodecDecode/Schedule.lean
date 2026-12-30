import CodecDecode.Base

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def stream (xs : Array Byte) (i c d : Nat) (ys : Bytes) (log : History) : Bytes → Report
  | [] => if d > 1 then bad 2 1 27 ys (.debit::log) else good 3 29 ys log
  | x::tail =>
    let h := fetch i x (.debit::log)
    if x = 61 then
      if c > 0 then bad 3 1 7 ys h else
      if d = 16 then .prefix 7 1 (stream xs (i+1) c 2 ys h tail) else
      if d = 4 then .prefix 8 1 (stream xs (i+1) c 0 ys h tail) else
      if d = 2 then .prefix 9 1 (stream xs (i+1) c 0 ys h tail) else bad 7 1 15 ys h
    else if d = 0 then bad 3 1 16 ys h else
      if d = 2 then bad 5 1 19 ys h else
      let l := answer x h
      if index x = 64 then bad 7 2 22 ys l else
      let n := c*64+index x
      if d = 1 then .prefix 11 2 (stream xs (i+1) n 64 ys l tail) else
        let q := d/4
        let a := Fin.ofNat 256 (n/q)
        .prefix 11 2 (stream xs (i+1) (n-n/q*q) q (ys++[a]) (emit xs (ys.length+1) a l) tail)

def sc (xs : Array Byte) := xs.size*3/4+1

def forecastS (xs : Array Byte) :=
  Report.prefix 1 0 (stream xs 0 0 1 [] (initLog xs (sc xs)) xs.toList)

structure Route (t : Tool) (xs : Array Byte) (cap pc : Nat) (r : Regs)
    (ys : Bytes) (log : History) (target : Option Bytes) (ticks fuel : Nat) (z : Report) : Prop where
  result : z.result = target.map (ys ++ ·)
  count : z.steps ≤ ticks
  price : z.fee ≤ fuel
  run : ∀ b, Ready t xs cap b (active pc r xs (1::ys) cap (b+z.fee) log) z

theorem onward {t xs cap pc r ys log result ticks fuel ticks' fuel' z n f}
    {pc' front log' result'} {K : Regs → Prop}
    (go : ∀ b, ∃ u, advance t n (active pc r xs (1::ys) cap (b+f) log) =
      active pc' u xs (1::front) cap b log' ∧ K u)
    (again : ∀ u, K u → Route t xs cap pc' u front log' result' ticks' fuel' z)
    (eq : result.map (ys ++ ·) = result'.map (front ++ ·))
    (time : n+ticks' ≤ ticks) (cost : f+fuel' ≤ fuel) :
    Route t xs cap pc r ys log result ticks fuel (.prefix n f z) := by
  obtain ⟨u,_,hu⟩ := go 0
  have recurs := again u hu
  refine ⟨recurs.result.trans eq.symm,Nat.le_trans (Nat.add_le_add_left recurs.count _) time,
    Nat.le_trans (Nat.add_le_add_left recurs.price _) cost,fun b => ?_⟩
  obtain ⟨w,e,hw⟩ := go (b+z.fee)
  rw [Nat.add_assoc,Nat.add_comm z.fee] at e
  exact before e ((again w hw).run b)

theorem cons_map (ys chunk : Bytes) (out : Option Bytes) :
    (out.map (chunk ++ ·)).map (ys ++ ·) = out.map ((ys++chunk) ++ ·) := by
  cases out <;> simp

def Bits (i j c d : Nat) :=
  (d = 1 ∧ c = 0 ∧ 4*j ≤ 3*i) ∨ (d = 64 ∧ c < 64 ∧ 4*j+3 ≤ 3*i) ∨
  (d = 16 ∧ c < 16 ∧ 4*j+2 ≤ 3*i) ∨ (d = 4 ∧ c < 4 ∧ 4*j+1 ≤ 3*i) ∨
  ((d = 2 ∨ d = 0) ∧ c = 0 ∧ 4*j ≤ 3*i)

theorem shift {i j c d v : Nat} (h : Bits i j c d) (s : d = 64 ∨ d = 16 ∨ d = 4)
    (a : v < 64) :
    let n := c*64+v
    let q := d/4
    Bits (i+1) (j+1) (n-n/q*q) q := by
  unfold Bits at *
  rcases s with rfl|rfl|rfl <;> dsimp only <;> omega

structure Prediction (t : Tool) (xs : Array Byte) (ticks fuel : Nat) (z : Report) : Prop where
  result : z.result = Codec.Block.decode xs.toList
  count : z.steps+1 ≤ ticks
  price : z.fee ≤ fuel
  run : ∀ b, Ready t xs (t.space xs.size) b (begin xs (b+z.fee)) z

end Codec.Decoders
