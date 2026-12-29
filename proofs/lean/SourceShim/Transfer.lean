import SourceShim.Selection
import KvShim.Delivery

namespace SourceShim
open HostSources
open KeyValue (Input Resource grow paste pack output Space valueCap)

inductive Stop where
  | missing | error | delivered
  deriving DecidableEq, Repr

structure Transfer where
  stop : Stop
  effects : List Action
  after : Input
  code : Int
  deriving DecidableEq, Repr

/-- Only after acquiring the private buffer are exports, 32-bit
    addition, raw and whole-page limits, bump and memory consulted. -/
def store (i : Input) (r : Resource) (bs : Bytes) : Transfer :=
  let n := bs.length
  let target := i.bump + n
  if !i.exports then ⟨.missing,[],i,-500⟩
  else if !KvShim.reserve i r target then ⟨.error,[],i,-500⟩
  else
    let resize := if target > i.memory.length then [Action.growth target] else []
    let mem := grow i target
    if !r.canBump then ⟨.error,resize,{i with memory := mem},-500⟩
    else if !r.canCopy then
      ⟨.error,resize ++ [.bump target],⟨mem,target,true⟩,-500⟩
    else
      ⟨.delivered,resize ++ [.bump target,.copy i.bump n],
        ⟨paste mem i.bump bs,target,true⟩,pack i.bump n⟩

def Transfer.out (y : Transfer) (gen : Generator) (n : Nat) : Result :=
  let site := if y.stop = .delivered then [Action.exit y.code n] else []
  ⟨.lookup :: (y.effects ++ site ++ [.reply y.code]),y.after,gen,y.code⟩

theorem store_exact (g i r bs) (h : bs.length ≤ valueCap) :
    (store i r bs).out g bs.length = deliver g i r bs := by
  have lim : (!KvShim.reserve i r (i.bump+bs.length)) = true ↔
      ¬ Space i r (i.bump+bs.length) := by simp [← KvShim.room]
  cases ex : i.exports
  · simp [store,ex,Transfer.out,deliver,record,HostSources.failure]
  simp only [store,ex,Bool.not_true,Bool.false_eq_true,if_false,lim,
    deliver,if_true,output,if_neg (Nat.not_lt.mpr h)]
  split
  · rfl
  split
  · simp [Transfer.out,stages]
  split <;> simp [Transfer.out,stages]

theorem same_stop {i j bs cs} (eq : shape i = shape j) (sizes : bs.length = cs.length) (r) :
    (store i r bs).stop = (store j r cs).stop := by
  obtain ⟨ptr,mem,ex⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  simp only [store,KvShim.reserve,ptr,mem,ex,sizes]
  repeat' first | rfl | split

end SourceShim
