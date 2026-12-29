import BufferWasm.Emit

namespace BufferWasm
open BufferCore

theorem load {ts : List Ty} {i j : Nat} (dst : ts[i]? = some .num)
    (src : ts[j]? = some .num) (p : PC) (k r) (w : World) (bound : w.heap.top ≤ 65536)
    (ok : ¬Failed (exec ⟨.live k,r,w⟩ (.load i j))) :
    segment ts (.load i j) p ⟨.live k,r,w⟩ =
      image ts p (exec ⟨.live k,r,w⟩ (.load i j)) := by
  cases get : r j with
  | none => simp [Failed,exec,get,invalid] at ok
  | some a =>
    cases mem : w.heap.read a.toNat with
    | none => simp [Failed,exec,get,mem,invalid] at ok
    | some v =>
      have fit : a.toNat < 65536 := Nat.lt_of_lt_of_le (read_exact mem).2.1 bound
      have read := local_read src get
      obtain ⟨page,store⟩ := read_page (w := w) mem
      simp only [value] at read
      simp only [segment,emit,prepend,List.foldr,List.length,walk,image,step,action,
        read,exec,get,mem,assign,narrow a (by omega),if_pos fit,page,store,
        widen v.toNat (by have := v.toNat_lt; omega)]
      exact set_value dst r _ p _

theorem store {ts : List Ty} {i j : Nat} (ptr : ts[i]? = some .num)
    (src : ts[j]? = some .num) (p : PC) (k r) (w : World) (bound : w.heap.top ≤ 65536)
    (ok : ¬Failed (exec ⟨.live k,r,w⟩ (.store i j))) :
    segment ts (.store i j) p ⟨.live k,r,w⟩ =
      image ts p (exec ⟨.live k,r,w⟩ (.store i j)) := by
  cases x : r i <;> cases y : r j <;> try simp [Failed,exec,invalid,x,y] at ok
  rename_i a v
  have write : w.heap.writable a.toNat := by
    by_cases h : w.heap.writable a.toNat
    · exact h
    · simp [h] at ok
  have fit : a.toNat < 65536 := Nat.lt_of_lt_of_le write.2 bound
  have read1 := local_read ptr x
  have read2 := local_read src y
  simp only [value] at read1 read2
  simp only [segment,emit,prepend,List.foldr,List.length,walk,image,step,action,read1,read2,
    exec,x,y,if_pos write,narrow a (by omega),if_pos fit,write_page]

theorem allocate {ts : List Ty} {i j : Nat} (dst : ts[i]? = some .num)
    (src : ts[j]? = some .num) (p : PC) (k r w)
    (ok : ¬Failed (exec ⟨.live k,r,w⟩ (.alloc i j))) :
    segment ts (.alloc i j) p ⟨.live k,r,w⟩ =
      image ts p (exec ⟨.live k,r,w⟩ (.alloc i j)) := by
  cases get : r j with
  | none => simp [Failed,exec,get,invalid] at ok
  | some a =>
    cases mem : w.heap.reserve a.toNat with
    | none => simp [Failed,exec,get,mem] at ok
    | some h =>
      obtain ⟨_,top,cap,_,small⟩ := reserve_exact mem
      have fit : a.toNat ≤ 65536 := by omega
      have enough : a.toNat < 2^31 ∧ (memory w).bump+a.toNat ≤ 65536 := by
        simp only [memory]; omega
      have read := local_read src get
      have addr := widen (memory w).bump (by simp only [memory]; omega)
      simp only [value] at read
      simp only [segment,emit,prepend,List.foldr,List.length,walk,image,step,action,read,
        exec,get,mem,assign,narrow a fit,if_pos enough,grow_page (w := w) mem,addr]
      exact set_value dst r _ p _

theorem payment (ts p k r w) :
    segment ts .pay p ⟨.live k,r,w⟩ = image ts p (exec ⟨.live k,r,w⟩ .pay) := by
  cases w with
  | mk heap credit log =>
    cases credit <;> rfl

theorem segment_sound {ts : List Ty} {op : Op} (check : opOK ts op = true)
    (p : PC) (s : State) (bound : s.world.heap.top ≤ 65536) (ok : ¬Failed (exec s op)) :
    segment ts op p s = image ts p (exec s op) := by
  rcases s with ⟨phase,r,w⟩
  cases phase with
  | live k =>
    cases op <;> simp [opOK,Op.ok] at check
    · exact literal check.2 _ _ _ _ _
    · exact copy check.2.1 check.2.2 _ _ _ _ ok
    · exact operation check.2.1 check.2.2.1 check.2.2.2 _ _ _ _ ok
    · exact load check.2.1 check.2.2 _ _ _ _ bound ok
    · exact store check.1 check.2 _ _ _ _ bound ok
    · exact allocate check.2.1 check.2.2 _ _ _ _ ok
    · exact payment ..
  | _ => simp only [segment,image,exec,halted]

end BufferWasm
