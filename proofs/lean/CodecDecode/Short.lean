import CodecDecode.Cuts

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Guarded (z : Report) : Prop := z.ok = true → ∃ h, z.log = .debit::h

theorem streamGuard (xs : Array Byte) (i c d : Nat) (ys : Bytes) (log : History) (tail : Bytes) :
    Guarded (stream xs i c d ys log tail) := by
  induction tail generalizing i c d ys log with
  | nil => rw [stream]; split <;> simp [Guarded,good,bad]
  | cons _ _ ih =>
    rw [stream]
    repeat' first | (apply ih) | dsimp only | split | (solve | simp [Guarded,bad])

theorem blockGuard (xs : Array Byte) (i : Nat) (ys : Bytes) (log : History) (tail : Bytes) :
    Guarded (groups xs i ys log tail) := by
  match tail with
  | [] | [_] | [_,_] | [_,_,_] => simp [groups,Guarded,good,bad]
  | a::v::c::d::tail =>
    rw [groups]
    repeat' first | (apply blockGuard xs (i+4) _ _ tail) | dsimp only | split | (solve | simp [Guarded,bad])

theorem guardPlan (t : Kind) (xs : Array Byte) : Guarded (plan t xs) := by
  cases t
  · simp only [plan,forecastB]
    split
    · exact blockGuard xs 0 [] _ _
    simp [Guarded,bad]
  exact streamGuard xs 0 0 1 [] _ _

theorem hiddenData (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464)
    {ys : Bytes} (canonical : format ys = xs.toList) :
    let b := chargeDue t xs - 1
    b < chargeDue t xs ∧ (doneAt t xs b).phase = .exhausted ∧
      readResult (doneAt t xs b) = none ∧
      (doneAt t xs b).world.output = some (filled (1::ys) ((tool t).space xs.size)) := by
  have p := predict t hx
  have eq := p.result.trans ((inverse xs.toList ys).mpr canonical)
  simp [Report.result] at eq
  obtain ⟨ok,data⟩ := eq
  obtain ⟨h,hist⟩ := guardPlan t xs ok
  have events : trace t xs = .returned ((plan t xs).word xs):: .write (delta xs) 0::.debit::h := by
    simp only [trace,Report.history,Report.exitLog,ok,hist,↓reduceIte]
  have fee := debits t hx
  rw [events] at fee
  simp only [spent] at fee
  let b := chargeDue t xs-1
  have low : b < chargeDue t xs := by unfold b; omega
  have short := unpaid t hx low
  refine ⟨low,short.stopped,short.hidden,?_⟩
  change (doneAt t xs b).world.output = _
  rw [short.memory,events,show chargeDue t xs-b = 1 by unfold b; omega]
  obtain ⟨_,r,pre,_⟩ := p.run 0
  have mem := memory_run (real (tool t)) (entry (tool t)).meter (plan t xs).steps
    (begin xs (0+(plan t xs).fee)) rfl
  rw [substitution] at mem
  change faithful (advance _ _ _) at mem
  rw [pre] at mem
  unfold faithful at mem
  simp only [active,Store.base,hist,image,data] at mem
  simp only [strip,delta]
  exact mem.symm

end Codec.Decoders
