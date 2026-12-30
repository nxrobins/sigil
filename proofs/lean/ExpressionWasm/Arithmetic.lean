import ExpressionWasm.Segments

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def outputType (op : Extra) : Ty := if op = .eq ∨ op = .gt then .flag else .num

-- This equality also covers trapping arithmetic. A failed partial
-- operation cannot be used as an ordinary zero-valued result.
theorem correspondence (o : Extra) (a b : Word) :
    scalar (arithmetic o) a b = (Extra.eval a b o).map (value (outputType o)) := by
  cases o <;> simp [scalar,arithmetic,Extra.eval,outputType,value,bit]
  all_goals split <;> simp_all [value]

theorem numeric_segment {ts : List Ty} {o : Extra} {x y z : Nat}
    (types : Op.check ts (.extra o x y z) = true)
    (p : PC) (k r w)
    (ok : ¬Failed (exec ⟨.live k,r,w⟩ (.extra o x y z))) :
    segment ts (.extra o x y z) p ⟨.live k,r,w⟩ =
      image ts p (exec ⟨.live k,r,w⟩ (.extra o x y z)) := by
  simp only [Op.check,decide_eq_true_eq] at types
  obtain ⟨_,dest,left,right⟩ := types
  cases l : r y <;> cases h : r z <;> try simp [exec,extraValue,l,h,invalid,Failed] at ok
  rename_i a b
  cases result : Extra.eval a b o with
  | none => simp [result] at ok
  | some v =>
    have read1 := local_read left l
    have read2 := local_read right h
    simp only [value] at read1 read2
    have set := BufferWasm.set_value (t := outputType o) dest r v blank (memory w)
    simp only [segment,emit,prepend,List.foldr,List.length,walk,image,step,action,resume,
      BufferWasm.action,read1,read2,correspondence,result,Option.map,exec,extraValue,
      l,h,Option.bind_eq_bind,Option.bind,assign]
    simp only [BufferWasm.action] at set
    rw [set]

theorem segment_sound {ts : List Ty} {op : Op} (check : opOK ts op = true)
    (p : PC) (s : State) (bound : s.world.heap.top ≤ 65536) (ok : ¬Failed (exec s op)) :
    segment ts op p s = image ts p (exec s op) := by
  cases op with
  | base o => exact basic_segment check p s bound ok
  | extra o x y z =>
    rcases s with ⟨phase,r,w⟩
    cases phase with
    | live k => exact numeric_segment check _ _ _ _ ok
    | _ => simp only [segment,image,exec,halted]

end ExpressionWasm
