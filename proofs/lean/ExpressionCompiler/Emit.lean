import ExpressionCompiler.Writes
import ExpressionCompiler.Scan

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem opener {xs r i d p} {w : World} {ys a} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (ac : r 26 = some a)
    (pos : p = payload xs + ys.length) (room : ys.length ≤ 3*xs.size) :
    ∃ r', tick writer true (live 11 r w) = live 12 r' (w.store p 66) ∧
      Keys xs r' (i+8) d (p+1) ∧ r' 26 = some a ∧ r' 39 = some (word (p+1+9)) := by
  obtain ⟨addr,allow⟩ := z.addr pos room
  have h : word i + 8 = word (i+8) := plus i 8
  have j : word p + 1 = word (p+1) := plus p 1
  have l : word (p+1) + 9 = word (p+1+9) := plus _ 9
  change ∃ r', unitStep _ true writer11 = _ ∧ _
  air_step [writer11,k.pc,k.pos,addr,allow,h,j,l]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,rfl,k.depth,rfl⟩,ac,rfl⟩

theorem emit_test {xs r i d p q} {w : World} (k : Keys xs r i d p)
    (stop : r 39 = some (word q)) (small : q ≤ 65536) (lo : p ≤ q)
    (pay : w.fuel ≠ 0) :
    ∃ r', tick writer true (live 12 r w) =
      live (if p < q then 13 else 14) r' w.pay ∧ Keys xs r' i d p ∧
      r' 26 = r 26 ∧ r' 39 = some (word q) := by
  have e : (if (if (word p).slt (word q) then (1 : Word) else 0) = 0
      then 14 else 13) = (if p < q then 13 else 14) := by
    by_cases l : p < q
    · rw [lt (by omega) small l,if_pos l];decide
    rw [ge (by omega) small (by omega),if_neg l];decide
  change ∃ r', unitStep _ true writer12 = _ ∧ _
  air_step [writer12,k.pc,stop,if_neg pay,e]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,rfl,stop⟩

theorem emit_byte {xs r i d p} {w : World} {ys a} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (ac : r 26 = some a)
    (pos : p = payload xs + ys.length) (room : ys.length ≤ 3*xs.size) :
    ∃ r', tick writer true (live 13 r w) =
      live 12 r' (w.store p (UInt8.ofBitVec (firstByte a))) ∧
      Keys xs r' i d (p+1) ∧ r' 26 = some (a.sshiftRight 7) ∧ r' 39 = r 39 := by
  obtain ⟨addr,allow⟩ := z.addr pos room
  have j : word p + 1 = word (p+1) := plus p 1
  change ∃ r', unitStep _ true writer13 = _ ∧ _
  air_step [writer13,k.pc,ac,addr,allow,j]
  rw [show UInt8.ofNat ((128 : Word) + (a &&& 127)).toNat =
    UInt8.ofBitVec (firstByte a) from stored a]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,rfl⟩,rfl,rfl⟩

theorem close_literal {xs r i d p} {w : World} {ys} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (a : Word) (ac : r 26 = some (a.sshiftRight 63))
    (pos : p = payload xs + ys.length) (room : ys.length ≤ 3*xs.size) :
    ∃ r', tick writer true (live 14 r w) =
      live 1 r' (w.store p (UInt8.ofBitVec (signGroup a))) ∧ Keys xs r' i (d+1) (p+1) := by
  obtain ⟨addr,allow⟩ := z.addr pos room
  have j : word p + 1 = word (p+1) := plus p 1
  have l : word d + 1 = word (d+1) := plus d 1
  change ∃ r', unitStep _ true writer14 = _ ∧ _
  air_step [writer14,k.pc,k.depth,ac,addr,allow,j,l,last_group]
  exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,rfl,rfl⟩

end ExpressionCompiler
