import ExpressionWasm.Arithmetic

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def codeFor (ops : List Op) (p : PC) : PC := prepend (ops.flatMap emit) p

theorem code_cons (op : Op) (ops : List Op) (p : PC) :
    codeFor (op::ops) p = prepend (emit op) (codeFor ops p) := by
  simp [codeFor,prepend,List.foldr_append]

-- A hint supplies the continuation after the block's operations. Its
-- label stack is checked on every edge. 'skip' counts administrative
-- transitions on unconditional jumps or when leaving a loop.
structure Hint where
  tail : PC
  skip : Nat := 0
deriving DecidableEq, Repr

abbrev Layout := List Hint

def atBlock (p : Program) (l : Layout) (k : Nat) : Option PC := do
  let b ← p.blocks[k]?
  let h ← l[k]?
  return codeFor b.ops h.tail

def dest (p : Program) (l : Layout) (k : Nat) : PC :=
  (atBlock p l k).getD ⟨.stop,[]⟩

def target (p : Program) (l : Layout) (k : Nat) (c : PC) :=
  decide (atBlock p l k = some c)

theorem reached {p l k c} (ok : target p l k c = true) :
    dest p l k = c := by simp [dest,of_decide_eq_true ok]

def admin : PC → Option PC
  | ⟨.stop,x::xs⟩ => some ⟨x.normal,xs⟩
  | ⟨.block b k,ls⟩ => some ⟨b,⟨k,k⟩::ls⟩
  | ⟨.loop b k,ls⟩ => some ⟨b,⟨k,.loop b k⟩::ls⟩
  | ⟨.op (.basic (.br d)) _,ls⟩ => jump d ls
  | _ => none

def advance : Nat → PC → Option PC
  | 0,c => some c
  | n+1,c => (admin c).bind (advance n)

theorem admin_step {c d} (ok : admin c = some d) (r w) :
    step (.live c r [] w) = .live d r [] w := by
  rcases c with ⟨code,ls⟩
  cases code with
  | stop => cases ls <;> simp [admin] at ok; subst d; rfl
  | block | loop => simp [admin] at ok; subst d; rfl
  | cond => contradiction
  | op i k =>
    cases i <;> try contradiction
    rename_i op
    cases op <;> try contradiction
    rename_i depth
    change jump depth ls = some d at ok
    simp [step,action,branch,ok]

theorem advance_walk {c d n} (ok : advance n c = some d) (r w) :
    walk n (.live c r [] w) = .live d r [] w := by
  induction n generalizing c with
  | zero => simp [advance] at ok; subst d; rfl
  | succ n ih =>
    cases a : admin c <;> simp [advance,a] at ok
    rw [walk,admin_step a]
    exact ih ok

def exitCheck (p : Program) (l : Layout) (h : Hint) : Exit → Bool
  | .jump i => decide (0 < h.skip ∧ h.skip ≤ 12) &&
      (advance h.skip h.tail).any (target p l i)
  | .ret x => decide (h.tail.code = .op (.basic (.get x)) (.op (.basic .ret) .stop))
  | .branch x y n _ =>
    match h.tail.code with
    | .op (.basic (.get a)) (.cond t e k) =>
      let ls := ⟨k,k⟩ :: h.tail.labels
      decide (a = x) && target p l y ⟨t,ls⟩ && target p l n ⟨e,ls⟩
    | _ => false
  | .loop x y n =>
    match h.tail.code with
    | .op (.basic (.get a)) (.op (.basic .eqz) (.op (.basic (.brIf d)) k)) =>
      decide (a = x) && target p l y ⟨k,h.tail.labels⟩ &&
        ((jump d h.tail.labels).bind (advance h.skip)).any (target p l n)
    | _ => false

def exitMax (h : Hint) : Exit → Nat
  | .jump _ => h.skip
  | .loop .. => 3+h.skip
  | _ => 2

-- A refused loop debit ends the run before the test. Leaving the
-- loop can unwind more frames than entering the body.
def exitCost (h : Hint) (e : Exit) (s : State) : Nat :=
  match s.phase with
  | .live _ => match e with
    | .loop x .. => 3 + if s.regs x = some 0 then h.skip else 0
    | _ => exitMax h e
  | _ => 0

theorem exit_bound (h e s) : exitCost h e s ≤ exitMax h e := by
  unfold exitCost
  split
  · cases e <;> simp [exitMax]
    split <;> omega
  exact Nat.zero_le _

def position (p : Program) (l : Layout) : Phase → PC
  | .live k => dest p l k
  | _ => ⟨.stop,[]⟩

def project (p : Program) (l : Layout) (s : State) : VM :=
  image p.slots (position p l s.phase) s

theorem unconditional {p l h i} (ok : exitCheck p l h (.jump i) = true) (r w) :
    walk h.skip (.live h.tail r [] w) = .live (dest p l i) r [] w := by
  cases a : advance h.skip h.tail <;> simp [exitCheck,a] at ok
  rw [reached ok.2]
  exact advance_walk a r w

theorem conditional {p l h x y n m} (ok : exitCheck p l h (.branch x y n m) = true)
    (r w) (v : Word) (get : r x = some v) (flag : p.slots[x]? = some .flag) :
    walk 2 (.live h.tail (locals p.slots r) [] w) =
      .live (dest p l (if v = 0 then n else y)) (locals p.slots r) [] w := by
  have read := local_read flag get
  simp only [exitCheck] at ok
  split at ok
  · rename_i a t e k code
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,yes⟩,no⟩ := ok
    rw [show h.tail = ⟨.op (.basic (.get a)) (.cond t e k),h.tail.labels⟩ from
      congrArg (fun z => PC.mk z h.tail.labels) code]
    by_cases test : v = 0#64 <;>
      simp [walk,step,action,resume,BufferWasm.action,read,value,test,reached yes,reached no]
  · contradiction

theorem loop_test {p l h x y n} (ok : exitCheck p l h (.loop x y n) = true)
    (r w) (v : Word) (get : r x = some v) (flag : p.slots[x]? = some .flag) :
    walk (3 + if v = 0 then h.skip else 0) (.live h.tail (locals p.slots r) [] w) =
      .live (dest p l (if v = 0 then n else y)) (locals p.slots r) [] w := by
  have read := local_read flag get
  simp only [exitCheck] at ok
  split at ok
  · rename_i a d k code
    cases j : jump d h.tail.labels <;> simp [j] at ok
    rename_i q
    cases moved : advance h.skip q <;> simp [moved] at ok
    obtain ⟨⟨rfl,yes⟩,no⟩ := ok
    rw [show h.tail = ⟨.op (.basic (.get a)) (.op (.basic .eqz) (.op (.basic (.brIf d)) k)),h.tail.labels⟩ from
      congrArg (fun z => PC.mk z h.tail.labels) code]
    rw [compose]
    by_cases test : v = 0#64
    · simp [walk,step,action,resume,BufferWasm.action,read,value,bit,test,branch,j,reached no]
      exact advance_walk moved _ _
    · simp [walk,step,action,resume,BufferWasm.action,read,value,bit,test,reached yes]
  · contradiction

theorem exit_sound {p l h e} (link : exitCheck p l h e = true)
    (types : e.ok p.slots p.blocks.length = true) (s : State) (ok : ¬Failed (finish s e)) :
    walk (exitCost h e s) (image p.slots h.tail s) = project p l (finish s e) := by
  rcases s with ⟨ph,r,w⟩
  cases ph <;> try solve | simp only [project,image,finish,halted]
  cases e with
  | jump i => exact unconditional link _ _
  | ret x =>
    cases get : r x with
    | none => simp [Failed,finish,get,invalid] at ok
    | some v =>
      simp only [Exit.ok,decide_eq_true_eq] at types
      simp only [exitCheck,decide_eq_true_eq] at link
      have read := local_read types get
      rw [show h.tail = ⟨.op (.basic (.get x)) (.op (.basic .ret) .stop),h.tail.labels⟩ from
        congrArg (fun z => PC.mk z h.tail.labels) link]
      simp only [exitCost,exitMax,walk,image,step,action,resume,BufferWasm.action,read,value,project,finish,get]
      rfl
  | branch x y n m =>
    cases get : r x with
    | none => simp [Failed,finish,get,invalid] at ok
    | some v =>
      simp only [Exit.ok,decide_eq_true_eq] at types
      simp only [project,image,finish,get,position]
      exact conditional link r _ v get types.1
  | loop x y n =>
    cases get : r x with
    | none => simp [Failed,finish,get,invalid] at ok
    | some v =>
      simp only [Exit.ok,decide_eq_true_eq] at types
      simp only [project,image,finish,get,position]
      simp only [exitCost,get,Option.some.injEq]
      exact loop_test link r _ v get types.1


end ExpressionWasm
