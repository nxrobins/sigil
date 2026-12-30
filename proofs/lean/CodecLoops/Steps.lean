import CodecLoops.Buffer

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem pack_ok {p : Nat} (h : p ≤ 65536) :
    compute .mul p 4294967296 = some (p*4294967296) := by
  have range : p < 2^63 ∧ (4294967296 : Nat) < 2^63 := by omega
  have bound : p*4294967296 < 2^63 := by omega
  simp [compute,range,guard,bound]

theorem add_ok {p n : Nat} (hp : p ≤ 65536) (hn : n ≤ 65536) :
    compute .add (p*4294967296) n = some (p*4294967296+n) := by
  have range : p*4294967296 < 2^63 ∧ n < 2^63 := by omega
  have bound : p*4294967296+n < 2^63 := by omega
  simp [compute,range,guard,bound]

theorem lookup (r : Regs) (d x i : Nat) :
    put r d x i = if i = d then some x else r i := rfl

def advance (t : Tool) (k : Nat) (s : State) := run (spec t) true (entry t) k s

def active (pc : Nat) (r : Regs) (src : Array Byte) (ys : Bytes)
    (cap b : Nat) (log : List Event) : State :=
  ⟨.live pc,r,⟨src,some (filled ys cap),b,log⟩⟩

def delta (xs : Array Byte) := 1024 + xs.size

theorem combine (t k l s) :
    advance t (k+l) s = advance t l (advance t k s) := by
  induction k generalizing s with
  | zero => simp [advance,run]
  | succ k ih =>
    rw [Nat.succ_add]
    unfold advance at *
    simp only [run]; exact ih _

abbrev History := List Event

def send (xs : Array Byte) (j x : Nat) (log : History) : History :=
  .write (delta xs+j) (digit x) :: .call x (digit x).val :: .debit :: log

def pad (xs : Array Byte) (j : Nat) (log : History) : History :=
  .write (delta xs+j) 61 :: log

def fetch (i : Nat) (v : Byte) (log : History) : History :=
  .read (1024+i) v :: log

-- These rules only simplify concrete prefixes. The kernel still checks
-- the guarded operations, domain checks and byte addresses individually.
macro "walk" "[" hs:term,* "]" : tactic =>
  `(tactic| simp (config := {maxSteps := 800000}) (disch :=
       first | omega | (simp only [List.length_append,List.length_cons,List.length_nil] <;> omega))
       [advance,run,begin,active,step,entry,entry0,entry1,List.getElem?_cons,
         block,perform,act,evaluate,compute,guard,Store.base,lookup,if_pos,if_neg,finish,
         empty,delta,charge,spec,checkedCall,summary,Tool.encoder,domain,size,push,send,
         fetch,pad,Nat.add_sub_cancel_left,Fin.ofNat_val_eq_self,pack_ok,add_ok,$[$hs:term],*])

def closed (r : Regs) (xs : Array Byte) (ys : Bytes) (cap b : Nat) (log : History) : State :=
  let v := packed xs cap
  ⟨.done v,r,⟨xs,some (filled ys cap),b,.returned v :: log⟩⟩

def returns (xs : Array Byte) (ys : Bytes) (cap b : Nat) (log : History) (s : State) :=
  ∃ r, s = closed r xs ys cap b log

theorem offset (base j n : Nat) : base + j + n - base = j + n := by omega

end Codec.Loops
