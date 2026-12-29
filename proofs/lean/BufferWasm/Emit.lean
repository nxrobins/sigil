import BufferWasm.Representation

namespace BufferWasm
open BufferCore

def ins : Bin → Ins
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .lt => .ltS
  | .ge => .geS
  | .le => .leS

def emit : Op → List Ins
  | .lit i x => [.long x.toNat,.set i]
  | .copy i j => [.get j,.set i]
  | .bin o i j k => [.get j,.get k,ins o,.set i]
  | .load i j => [.get j,.wrap,.load8,.extend,.set i]
  | .store i j => [.get i,.wrap,.get j,.store8]
  | .alloc i j => [.get j,.wrap,.call 4,.extend,.set i]
  | .pay => [.int 1,.call 0]

def prepend (code : List Ins) (p : PC) : PC := ⟨code.foldr Code.op p.code,p.labels⟩

def segment (ts : List Ty) (op : Op) (p : PC) (s : State) :=
  walk (emit op).length (image ts (prepend (emit op) p) s)

def opOK (ts : List Ty) (op : Op) := op == .pay || op.ok ts

theorem set_value {ts : List Ty} {i : Nat} {t} (slot : ts[i]? = some t)
    (r : Regs) (v : Word) (p : PC) (w : Store) :
    action (.set i) p (locals ts r) [value t v] w =
      .live p (locals ts (put r i v)) [] w := by
  simp [action,exists_slot slot,change_slot slot]

theorem literal {ts : List Ty} {i : Nat} (slot : ts[i]? = some .num)
    (v : Word) (p : PC) (j r w) :
    segment ts (.lit i v) p ⟨.live j,r,w⟩ =
      image ts p (exec ⟨.live j,r,w⟩ (.lit i v)) := by
  change action (.set i) _ _ [.i64 (BitVec.ofNat 64 v.toNat)] _ = _
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact set_value slot r v p (memory w)

theorem copy {ts : List Ty} {i j : Nat} (dst : ts[i]? = some .num)
    (src : ts[j]? = some .num) (p : PC) (k r w)
    (ok : ¬Failed (exec ⟨.live k,r,w⟩ (.copy i j))) :
    segment ts (.copy i j) p ⟨.live k,r,w⟩ =
      image ts p (exec ⟨.live k,r,w⟩ (.copy i j)) := by
  cases get : r j with
  | none => simp [Failed,exec,get,invalid] at ok
  | some a =>
    have read := local_read src get
    simp only [value] at read
    simp only [segment,emit,prepend,List.foldr,List.length,walk,image,step,action,
      read,exec,get,assign]
    exact set_value dst r a p (memory w)

theorem binary_result (o : Bin) (p : PC) (r w) (a b : Word) :
    action (ins o) p r [.i64 b,.i64 a] w =
    .live p r [value (if o.arith then .num else .flag) (o.eval a b)] w := by
  cases o <;> simp [ins,action,Bin.arith,Bin.eval,value,bit]
  all_goals split <;> simp_all

theorem operation {ts : List Ty} {i j l : Nat} {o : Bin}
    (dst : ts[i]? = some (if o.arith then .num else .flag))
    (left : ts[j]? = some .num) (right : ts[l]? = some .num) (p : PC) (k r w)
    (ok : ¬Failed (exec ⟨.live k,r,w⟩ (.bin o i j l))) :
    segment ts (.bin o i j l) p ⟨.live k,r,w⟩ =
      image ts p (exec ⟨.live k,r,w⟩ (.bin o i j l)) := by
  cases x : r j <;> cases y : r l <;> simp [Failed,exec,invalid,x,y,assign] at ok
  rename_i a b
  have get1 := local_read left x
  have get2 := local_read right y
  simp only [value] at get1 get2
  have calcStep := binary_result o ⟨.op (.set i) p.code,p.labels⟩ (locals ts r) (memory w) a b
  simp only [segment,emit,prepend,List.foldr,List.length,walk,image,step,exec,x,y,assign]
  simp only [action,get1,get2] at calcStep ⊢
  rw [calcStep]
  exact set_value dst r _ p (memory w)

end BufferWasm
