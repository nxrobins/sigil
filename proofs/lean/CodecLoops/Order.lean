import CodecLoops.Trace
import CodecLoops.Memory

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- The trace reads and writes consecutive bytes in forward execution order.
def input : Event → Option (Nat × Byte)
 | .read i x => some (i,x)
 | _ => none

def output : Event → Option (Nat × Byte)
 | .write i x => some (i,x)
 | _ => none

def alloc : Event → Option (Nat × Nat)
 | .alloc i x => some (i,x)
 | _ => none

def targets : Event → Option Nat
 | .call i _ => some i
 | _ => none

def cells (i : Nat) : Bytes → List (Nat × Byte)
 | [] => []
 | x::xs => (i,x) :: cells (i+1) xs

theorem order (t : Kind) (xs : Array Byte) (i j : Nat) (l : History) (ys : Bytes) :
    let z := events t xs i j l ys
    z.filterMap input = (cells (1024+i) ys).reverse ++ l.filterMap input ∧
    z.filterMap output = (cells (delta xs+j) (format ys)).reverse ++ l.filterMap output ∧
    z.filterMap alloc = l.filterMap alloc ∧
    (z.filterMap targets).length = (l.filterMap targets).length + (4*ys.length+2)/3 ∧
    spent z = spent l + cost t ys.length := by
  match ys with
  | [] | [a] | [a,b] =>
    cases t <;> simp [events,format,lone,pair,pad,send,fetch,one_eq,two_eq,
      delta,cells,input,output,alloc,targets,spent,cost,List.reverse_cons,Nat.add_assoc]
  | a::b::c::tail =>
    obtain ⟨h,k,o,p,q⟩ := order t xs (i+3) (j+4) (triple t xs i j a b c l) tail
    dsimp only [events,List.length_cons]
    rw [h,k,o,p,q,(width_step t tail.length).2]
    cases t <;> simp [format,three_eq,send,fetch,triple,cells,input,output,alloc,
      targets,spent,cost,List.reverse_cons,Nat.add_assoc] <;> omega

theorem complete_order (t : Kind) (xs : Array Byte) :
    let z := history t xs
    z.filterMap input = (cells 1024 xs.toList).reverse ∧
    z.filterMap output = (cells (1024+xs.size) (format xs.toList)).reverse ∧
    z.filterMap alloc = [(1024+xs.size,(xs.size+2)/3*4)] ∧
    (z.filterMap targets).length = (4*xs.size+2)/3 ∧
    spent z = cost t xs.size := by
  simpa [history,input,output,alloc,targets,spent,delta] using
    order t xs 0 0 [.alloc (delta xs) ((xs.size+2)/3*4)] xs.toList

end Codec.Loops
