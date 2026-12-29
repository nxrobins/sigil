import CodecLoops.Steps

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Kind where
  | block | stream
deriving DecidableEq, Repr

def Kind.tool : Kind → Tool
  | .block => .encode
  | .stream => .streamEncode

def Kind.head : Kind → Nat
  | .block => 4
  | .stream => 1

def Kind.start : Kind → Nat
  | .block => 3
  | .stream => 1

def Kind.stride : Kind → Nat
  | .block => 2
  | .stream => 12

-- Counts include the terminating loop test. The first encoder tests once
-- per complete group and the second once per input byte.
def cost (t : Kind) (n : Nat) :=
  (4*n+2)/3 + (if t = .block then n/3 else n) + 1

def clock (t : Kind) (n : Nat) :=
  match t with
  | .block => 2*(n/3) + if n%3 = 1 then 7 else 8
  | .stream => 4*n + if n%3 = 0 then 5 else 6

def ticks (t : Kind) (n : Nat) := clock t n - t.start - 1

-- Expected order of events. The block encoder reads all bytes of a group
-- before any calls. The other encoder interleaves reads with output.
def lone (t : Kind) (xs : Array Byte) (i j : Nat) (a : Byte) (log : History) :=
  let l := send xs j (a.val/4) (fetch i a (.debit :: log))
  let l := match t with | .block => l | .stream => .debit :: l
  pad xs (j+3) (pad xs (j+2) (send xs (j+1) (a.val%4*16) l))

def pair (t : Kind) (xs : Array Byte) (i j : Nat) (a b : Byte) (log : History) :=
  let l := fetch i a (.debit :: log)
  let l := match t with
    | .block => send xs j (a.val/4) (fetch (i+1) b l)
    | .stream => fetch (i+1) b (.debit :: send xs j (a.val/4) l)
  let l := send xs (j+1) (a.val%4*16+b.val/16) l
  let l := match t with | .block => l | .stream => .debit :: l
  pad xs (j+3) (send xs (j+2) (b.val%16*4) l)

def triple (t : Kind) (xs : Array Byte) (i j : Nat) (a b c : Byte) (log : History) :=
  let l := fetch i a (.debit :: log)
  let s := a.val%4*16+b.val/16
  let l := match t with
    | .block => send xs (j+1) s (send xs j (a.val/4) (fetch (i+2) c (fetch (i+1) b l)))
    | .stream => fetch (i+2) c (.debit ::
        send xs (j+1) s (fetch (i+1) b (.debit :: send xs j (a.val/4) l)))
  send xs (j+3) (c.val%64) (send xs (j+2) (b.val%16*4+c.val/64) l)

def events (t : Kind) (xs : Array Byte) (i j : Nat) (log : History) : Bytes → History
  | [] => .debit :: log
  | [a] => lone t xs i j a log
  | [a,b] => pair t xs i j a b log
  | a::b::c::tail => events t xs (i+3) (j+4) (triple t xs i j a b c log) tail

def history (t : Kind) (xs : Array Byte) :=
  let n := (xs.size+2)/3*4
  Event.returned (packed xs n) :: events t xs 0 0 [.alloc (delta xs) n] xs.toList

theorem residue (x d : Nat) : x - x/d*d = x%d := Nat.mod_eq_sub_div_mul.symm

theorem width_step (t : Kind) (n : Nat) :
    ticks t (n+3) = t.stride + ticks t n ∧
    cost t (n+3) = cost t n + (if t = .block then 5 else 7) := by
  cases t <;> simp [ticks,clock,Kind.start,Kind.stride,cost] <;>
    split <;> omega

end Codec.Loops
