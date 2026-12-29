import CodecLoops.Recovery

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- All nonempty chronological prefixes start with the unique allocation.
def Written (xs : Array Byte) (z : History) :=
  let n := (xs.size+2)/3*4
  ∃ front : Bytes, (∃ tail, format xs.toList = front ++ tail) ∧
    z.filterMap alloc = [(delta xs,n)] ∧
    z.filterMap output = (cells (delta xs) front).reverse ∧
    image (delta xs) z = some (filled front n)

theorem trace_shape (t : Kind) (xs : Array Byte) :
    ∃ head, history t xs = head ++ [Event.alloc (delta xs) ((xs.size+2)/3*4)] := by
  let n := (xs.size+2)/3*4
  let allocRow := Event.alloc (delta xs) n
  obtain ⟨row,h⟩ := first_debit t xs 0 0 [allocRow] xs.toList
  let head := Event.returned (packed xs n) :: row ++ [.debit]
  refine ⟨head,?_⟩
  change Event.returned _ :: events _ _ _ _ [allocRow] _ = head ++ [allocRow]
  rw [h]; simp [head,n]

theorem written_prefix (t : Kind) (xs : Array Byte) {z : History}
    (nz : z ≠ []) (pre : ∃ d, history t xs = d ++ z) : Written xs z := by
  let n := (xs.size+2)/3*4
  let allocRow := Event.alloc (delta xs) n
  obtain ⟨head,eq⟩ := trace_shape t xs
  obtain ⟨d,long⟩ := pre
  rw [eq] at long
  have small : d.length ≤ head.length := by
    have h := congrArg List.length long
    simp at h
    have : 0 < z.length := by cases z <;> simp_all
    omega
  have j : z = head.drop d.length ++ [allocRow] := by
    have h := congrArg (List.drop d.length) long
    rw [List.drop_append_of_le_length small,List.drop_left] at h
    exact h.symm
  let e := head.drop d.length
  change z = e ++ [allocRow] at j
  have g : history t xs = d ++ (e ++ [allocRow]) := eq.trans (long.trans (by rw [j]))
  obtain ⟨_,out,one,_,_⟩ := complete_order t xs
  rw [g] at out one
  simp only [List.filterMap_append,List.filterMap_cons,List.filterMap_nil,allocRow,alloc,output,
    List.append_nil] at out one
  have no : e.filterMap alloc = [] := by
    have a := congrArg List.length one
    simp at a
    exact List.length_eq_zero_iff.mp (by omega)
  let k := (e.filterMap output).length
  let ys := format xs.toList
  have pre : e.filterMap output = (cells (delta xs) (ys.take k)).reverse := by
    have q := congrArg List.reverse out
    rw [List.reverse_append,List.reverse_reverse] at q
    rw [←takeCells]
    change e.filterMap output = ((cells (1024+xs.size) (format xs.toList)).take k).reverse
    rw [←q]
    have klen : k = (e.filterMap output).reverse.length := by simp [k]
    rw [klen,List.take_left,List.reverse_reverse]
  have fit : (ys.take k).length ≤ n := by
    have hlen : ys.length = n := by simp [ys,n,Codec.length]
    simp only [List.length_take]
    omega
  unfold Written
  rw [j]
  refine ⟨ys.take k,⟨ys.drop k, (List.take_append_drop k ys).symm⟩,?_,?_,recover _ _ _ _ no pre fit⟩
  · simp [allocRow,no,alloc,n]
  · simp [allocRow,output,pre]

-- Even a zero budget allocates before the first attempted debit.
theorem shorter (t : Kind) (xs : Array Byte) (b : Nat) :
    let z := strip (cost t xs.size-b) (history t xs)
    z ≠ [] ∧ ∃ d, history t xs = d ++ z := by
  obtain ⟨head,eq⟩ := trace_shape t xs
  let a := Event.alloc (delta xs) ((xs.size+2)/3*4)
  have sp (z : History) : spent (z++[a]) = spent z := by
    induction z with
    | nil => simp [a,spent]
    | cons v z ih => cases v <;> simp [spent,ih]
  have paid := (complete_order t xs).2.2.2.2
  rw [eq,sp] at paid
  obtain ⟨d,e,g,j⟩ := unpay (n := cost t xs.size-b) head [a] (by omega)
  dsimp only
  rw [eq,j]
  exact ⟨by simp,d,by rw [g,List.append_assoc]⟩

theorem width_remaining (t : Kind) (xs : Array Byte) (b : Nat) :
    Written xs (strip (cost t xs.size-b) (history t xs)) :=
  written_prefix t xs (shorter t xs b).1 (shorter t xs b).2

theorem lower_output {t : Kind} {xs : Array Byte} {k high low : Nat}
    (enough : cost t xs.size ≤ high) (under : low < cost t xs.size)
    (trace : (reached t.tool xs high k).world.log = history t xs) :
    let u := reached t.tool xs low k
    let n := (xs.size+2)/3*4
    u.phase = .exhausted ∧ readResult u = none ∧
      ∃ front : Bytes, (∃ tail, format xs.toList = front ++ tail) ∧
        u.world.log.filterMap alloc = [(delta xs,n)] ∧
        u.world.log.filterMap output = (cells (delta xs) front).reverse ∧
        u.world.output = some (filled front n) := by
  have charge := (complete_order t xs).2.2.2.2
  have due : low < spent (reached t.tool xs high k).world.log := by rw [trace,charge]; exact under
  obtain ⟨a,b,m⟩ := memory_refused (by omega) due
  have hist := (first_unpaid t.tool xs k high low (by omega) due).2.2
  rw [trace,charge] at m hist
  obtain ⟨front,tail,one,out,good⟩ := width_remaining t xs low
  refine ⟨a,b,front,tail,?_,?_,m.trans good⟩
  · rw [hist]; exact one
  · rw [hist]; exact out

end Codec.Loops
