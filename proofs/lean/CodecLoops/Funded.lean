import CodecLoops.Loop

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def capacity (xs : Array Byte) := (xs.size+2)/3*4

theorem sizes (xs : Array Byte) (t : Kind) :
    capacity xs = (format xs.toList).length ∧
    capacity xs = t.tool.space xs.size := by
  cases t <;> simp [capacity,Codec.length,Kind.tool,Tool.space]
  split <;> omega

theorem bounds (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 4096) :
    1024+xs.size+capacity xs ≤ 10584 ∧
    clock t xs.size ≤ (if t = .block then 2738 else 16390) ∧
    1 ≤ cost t xs.size ∧ cost t xs.size ≤ (if t = .block then 6828 else 9559) := by
  cases t <;> simp [clock,cost,capacity] <;> split <;> omega

theorem clock_eq (t : Kind) (n : Nat) :
    clock t n = t.start + ticks t n + 1 := by
  cases t <;> simp [ticks,clock,Kind.start] <;> split <;> omega

theorem begin_loop (t : Kind) (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 4096) :
    ∃ r, advance t.tool t.start (begin xs b) =
      active t.head r xs [] (capacity xs) b [.alloc (delta xs) (capacity xs)] ∧
      ready t r xs 0 0 (capacity xs) := by
  cases t <;> simp [Kind.start,Kind.head,Kind.tool,ready,capacity]
  · exact Triples.start xs b hx
  · exact Streaming.start xs b hx

theorem final_step {xs : Array Byte} {ys cap b log s} {t : Kind}
    (page : 1024+xs.size+cap ≤ 65536)
    (h : pending t.tool xs ys cap b log s) :
    s.phase = .live 9 ∧ returns xs ys cap b log (advance t.tool 1 s) := by
  obtain ⟨r,rfl,p,q⟩ := h
  refine ⟨rfl,?_⟩
  cases t <;> simp [Kind.tool] at p q ⊢
  · exact lastBlock (b := b) (log := log) (ys := ys) page p q
  · exact last (b := b) (log := log) (ys := ys) page p q

theorem at_return {xs : Array Byte} (t : Kind) (b : Nat) (hx : xs.size ≤ 4096) :
    let log := [Event.alloc (delta xs) (capacity xs)]
    pending t.tool xs (format xs.toList) (capacity xs) b (events t xs 0 0 log xs.toList)
      (advance t.tool (t.start + ticks t xs.size) (begin xs (b + cost t xs.size))) := by
  have page := (bounds t hx).1
  obtain ⟨r,e,h⟩ := begin_loop t xs (b + cost t xs.size) hx
  rw [combine,e]
  have loop := encode_loop t xs (capacity xs) b hx (by omega)
    xs.toList [] 0 [.alloc (delta xs) (capacity xs)] r (by simp) (by simp)
    (by decide) (by simp [capacity,Codec.length]) h
  simpa only [List.nil_append,List.length_nil,Array.length_toList] using loop

theorem funded {xs : Array Byte} (t : Kind) (hx : xs.size ≤ 4096)
    {budget : Nat} (enough : cost t xs.size ≤ budget) :
    let k := clock t xs.size
    let s := reached t.tool xs budget k
    (reached t.tool xs budget (k-1)).phase = .live 9 ∧
    s.phase = .done (packed xs (capacity xs)) ∧
    readResult s = some (format xs.toList) ∧
    s.world = ⟨xs,some (filled (format xs.toList) (capacity xs)),
      budget-cost t xs.size,history t xs⟩ := by
  have page : 1024+xs.size+capacity xs ≤ 65536 := by have := (bounds t hx).1; omega
  have endState := at_return t (budget-cost t xs.size) hx
  rw [Nat.sub_add_cancel enough] at endState
  obtain ⟨before,r,done⟩ := final_step page endState
  dsimp only [reached]
  rw [clock_eq,Nat.add_sub_cancel,substitution,substitution]
  rw [← combine] at done
  unfold advance at done
  rw [done]
  refine ⟨before,rfl,?_,rfl⟩
  have size := (sizes xs t).1
  rw [size] at page ⊢
  exact exposes _ _ _ (Nat.le_refl _) page

end Codec.Loops
