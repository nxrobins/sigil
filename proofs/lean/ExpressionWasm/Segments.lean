import ExpressionWasm.Machine

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def arithmetic : Extra → Num
  | .eq => Num.eq | .gt => .gtS | .band => .and | .bor => .or
  | .shr => .shrS | .divS => .divS | .remS => .remS

def emit : Op → List Ins
  | .base o => (BufferWasm.emit o).map Ins.basic
  | .extra o x y z =>
    [.basic (.get y),.basic (.get z),.numeric (arithmetic o),.basic (.set x)]

def prepend (code : List Ins) (p : PC) : PC := ⟨code.foldr Code.op p.code,p.labels⟩

def segment (ts : List Ty) (op : Op) (p : PC) (s : State) :=
  walk (emit op).length (image ts (prepend (emit op) p) s)

def opOK (ts : List Ty) : Op → Bool
  | .base op => BufferWasm.opOK ts op
  | .extra o x y z => Op.check ts (.extra o x y z)

def plain : BufferWasm.Ins → Bool
  | .br _ | .brIf _ => false
  | _ => true

def attach (xs : List BufferWasm.Ins) : BufferWasm.VM → BufferWasm.VM
  | .live _ r s w => .live (BufferWasm.prepend xs blank) r s w
  | .halt z w => .halt z w

theorem scalar_step {i} (h : plain i = true) (xs p r s w) :
    action (.basic i) (prepend (xs.map Ins.basic) p) r s w =
      resume (prepend (xs.map Ins.basic) p) (BufferWasm.action i blank r s w) ∧
    BufferWasm.action i (BufferWasm.prepend xs blank) r s w =
      attach xs (BufferWasm.action i blank r s w) := by
  constructor
  · cases i <;> first | rfl | contradiction
  · unfold BufferWasm.action
    split <;> try contradiction
    all_goals repeat' first | rfl | split

theorem straight (xs : List BufferWasm.Ins) (ok : xs.all plain = true)
    (p : PC) (v : BufferWasm.VM) :
    walk xs.length (resume (prepend (xs.map Ins.basic) p) v) =
      resume p (BufferWasm.walk xs.length (attach xs v)) := by
  induction xs generalizing v with
  | nil => cases v <;> rfl
  | cons i xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨hi,rest⟩ := ok
    cases v with
    | halt z w => simp [attach,resume,halted,BufferWasm.halted]
    | live old r s w =>
      change walk xs.length (action (.basic i) (prepend (xs.map Ins.basic) p) r s w) =
        resume p (BufferWasm.walk xs.length
          (BufferWasm.action i (BufferWasm.prepend xs blank) r s w))
      rw [(scalar_step hi xs p r s w).1,(scalar_step hi xs p r s w).2]
      exact ih rest _

theorem basic_segment {ts : List Ty} {o : BufferCore.Op}
    (check : BufferWasm.opOK ts o = true) (p : PC) (s : State)
    (bound : s.world.heap.top ≤ 65536) (ok : ¬Failed (BufferCore.exec s o)) :
    segment ts (.base o) p s = image ts p (BufferCore.exec s o) := by
  have yes : (BufferWasm.emit o).all plain = true := by
    cases o <;> try rfl
    rename_i op _ _ _
    cases op <;> rfl
  have eq := straight _ yes p (BufferWasm.image ts blank s)
  have first : ∀ xs, attach xs (BufferWasm.image ts blank s) =
      BufferWasm.image ts (BufferWasm.prepend xs blank) s := by
    intro xs; cases s with | mk ph r w => cases ph <;> rfl
  have cast (q : PC) (a : State) : resume q (BufferWasm.image ts blank a) = image ts q a := by
    cases a with | mk ph r w => cases ph <;> rfl
  rw [first,cast] at eq
  unfold segment
  simp only [emit,List.length_map]
  rw [eq,←BufferWasm.segment,BufferWasm.segment_sound check _ s bound ok,cast]

end ExpressionWasm
