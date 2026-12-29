import CsvRead.Machine

namespace CsvRead

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Registers (f : Frame) (p n i k : Nat) (rs : Reads) : Prop where
  pointer : f.locals 5 = ↑p
  size : f.locals 7 = ↑n
  index : f.locals 11 = ↑i
  cut : f.locals 10 = ↑k
  stack : f.stack = []
  touched : f.reads = rs

theorem call_args (n) : call n = some ((1024 : Int),(n : Int),initial n) := by rfl

theorem error (e : Issue) (d m n b) :
    guest d m n (Response.error e).raw b =
      some ⟨.result (-(e.code : Int)),0,[]⟩ := by
  have lt := (pack_error e).2.2
  simp [guest, guard, call_args, test, isError, bit, returned, forward, Response.raw,
    execute, doOp, Frame.push, Frame.assign, numeric, initial, show 0 < e.code by
      simpa [Response.raw] using lt]

def packed (p n : Nat) : Int := ↑(p * word + n)

theorem range {p n : Nat} (hp : p ≤ memoryLimit) (hn : n ≤ fileLimit) :
    0 ≤ packed p n ∧ packed p n < 9223372036854775808 ∧
    packed p n / 4294967296 = ↑p ∧ packed p n - ↑p * 4294967296 = ↑n := by
  simp only [packed, word, fileLimit, memoryLimit] at *
  omega

theorem nonnegative (d : Reader) (m : Memory) (len b : Nat) (v : Int) (pos : 0 ≤ v) :
    ∃ l : Locals, l 2 = v ∧
      guest d m len v b = (execute empty unpack ⟨l,[],[]⟩).bind (loop d m b) := by
  simp [guest, guard, call_args, test, isError, bit, Int.not_lt.mpr pos,
    execute, doOp, Frame.push, Frame.assign, numeric, initial]
  refine ⟨_,?_,rfl⟩
  rfl

theorem div_step (l : Locals) (x y z : Int) (den : 0 < y) (pos : 0 ≤ x)
    (ok : x / y = z) (lo : 0 ≤ z) (hi : z < 9223372036854775808) :
    doOp empty .div ⟨l,[y,x],[]⟩ = some ⟨l,[z],[]⟩ := by
  simp [doOp, numeric, den, pos, ok, Frame.push,lo,hi]

theorem split_head (l : Locals) (p k : Nat) (small : (k : Int) < 9223372036854775808)
    (ok : ∀ a : Locals, doOp empty .div ⟨a,[↑k,l 2],[]⟩ =
      some ⟨a,[↑p],[]⟩) (tail : Segment) :
    ∃ l' : Locals, l' 5 = ↑p ∧ l' 2 = l 2 ∧
      execute empty (.num k :: .set 6 :: .get 2 :: .get 6 :: .div :: .set 5 :: tail)
        ⟨l,[],[]⟩ = execute empty tail ⟨l',[],[]⟩ := by
  have num (a) : doOp empty (.num k) a = some (a.push ↑k) := by simp [doOp,numeric,small]
  have put (j : Nat) (a vs b rs) : doOp empty (.set j) ⟨a,b::vs,rs⟩ =
      some ⟨fun k => if k = j then b else a k,vs,rs⟩ := by rfl
  have get (j : Nat) (a vs rs) : doOp empty (.get j) ⟨a,vs,rs⟩ =
      some ⟨a,a j::vs,rs⟩ := by rfl
  simp [execute,num,Frame.push,put,get,ok]
  refine ⟨_,?_,?_,rfl⟩ <;> rfl

theorem quotient (l : Locals) {p n : Nat} (raw : l 2 = packed p n)
    (hp : p ≤ memoryLimit) (hn : n ≤ fileLimit) (a : Locals) :
    doOp empty .div ⟨a,[4294967296,l 2],[]⟩ = some ⟨a,[↑p],[]⟩ := by
  obtain ⟨pos,_,div,_⟩ := range hp hn
  have smallP : (p : Int) < 9223372036854775808 := by unfold memoryLimit at hp; omega
  exact div_step a (l 2) 4294967296 ↑p (by decide) (raw.symm ▸ pos) (by rw [raw,div])
    (Int.natCast_nonneg _) smallP

theorem split_fields (l : Locals) {p n : Nat} (raw : l 2 = packed p n)
    (hp : p ≤ memoryLimit) (hn : n ≤ fileLimit) :
    ∃ f, Registers f p n 0 n [] ∧ execute empty unpack ⟨l,[],[]⟩ = some f := by
  obtain ⟨a,ptr,reg,step⟩ := split_head l p word (by decide) (quotient l raw hp hn)
    [.num word,.set 9,.get 5,.get 9,.mul,.set 8,.get 2,.get 8,.sub,.set 7,
     .get 7,.set 10,.num 0,.set 11]
  have val := reg.trans raw
  obtain ⟨_,_,_,sub⟩ := range hp hn
  have prod : (p : Int) * 4294967296 < 9223372036854775808 := by
    unfold memoryLimit at hp; omega
  have small : (n : Int) < 9223372036854775808 := by unfold fileLimit at hn; omega
  unfold unpack
  rw [step]
  simp [execute, doOp, Frame.push, Frame.assign, numeric, word,val,ptr,sub,prod,show 0 ≤ (p : Int) * 4294967296 by omega,small,
    show (p : Int)*4294967296 ≤ packed p n by omega]
  exact ⟨ptr,rfl,rfl,rfl,rfl,rfl⟩

theorem initialize_frame (d : Reader) (m : Memory) (len b : Nat) {p n : Nat}
    (hp : p ≤ memoryLimit) (hn : n ≤ fileLimit) :
    ∃ f, Registers f p n 0 n [] ∧ guest d m len (packed p n) b = loop d m b f := by
  obtain ⟨l,r,step⟩ := nonnegative d m len b _ (range hp hn).1
  obtain ⟨f,regs,hi⟩ := split_fields l r hp hn
  rw [hi] at step
  exact ⟨f,regs,step⟩

end CsvRead
