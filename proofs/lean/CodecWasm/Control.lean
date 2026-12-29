import CodecWasm.Effects

namespace CodecWasm
open Codec.Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def codeFor (ops : List Op) (p : PC) : PC := prepend (ops.flatMap emit) p

theorem code_cons (op : Op) (ops : List Op) (p : PC) :
    codeFor (op::ops) p = prepend (emit op) (codeFor ops p) := by
  simp [codeFor,prepend,List.foldr_append]

-- A hint supplies the continuation after the block's operations. Its
-- label stack is checked on every edge. 'skip' counts administrative
-- transitions only on unconditional jumps.
structure Hint where
  tail : PC
  skip : Nat := 0
deriving DecidableEq, Repr

abbrev Layout := List Hint

def atBlock (p : Fn) (l : Layout) (k : Nat) : Option PC := do
  let b ← p.blocks[k]?
  let h ← l[k]?
  return codeFor b.ops h.tail

def dest (p : Fn) (l : Layout) (k : Nat) : PC :=
  (atBlock p l k).getD ⟨.stop,[]⟩

def target (p : Fn) (l : Layout) (k : Nat) (c : PC) :=
  decide (atBlock p l k = some c)

theorem atTarget {p l k c} (ok : target p l k c = true) :
    dest p l k = c := by simp [dest,of_decide_eq_true ok]

def admin : PC → Option PC
  | ⟨.stop,x::xs⟩ => some ⟨x.normal,xs⟩
  | ⟨.block b k,ls⟩ => some ⟨b,⟨k,k⟩::ls⟩
  | ⟨.loop b k,ls⟩ => some ⟨b,⟨k,.loop b k⟩::ls⟩
  | ⟨.op (.br d) _,ls⟩ => jump d ls
  | _ => none

def advance : Nat → PC → Option PC
  | 0,c => some c
  | n+1,c => (admin c).bind (advance n)

theorem admin_step (f : Body) {c d} (ok : admin c = some d) (r w) :
    step f (.live c r [] w) = .live d r [] w := by
  rcases c with ⟨code,ls⟩
  cases code with
  | stop => cases ls <;> simp [admin] at ok; subst d; rfl
  | block | loop => simp [admin] at ok; subst d; rfl
  | cond => contradiction
  | op i k =>
    cases i <;> try contradiction
    rename_i depth
    change jump depth ls = some d at ok
    simp [step,action,branch,ok]

theorem advance_walk (f : Body) {c d n} (ok : advance n c = some d) (r w) :
    walk f n (.live c r [] w) = .live d r [] w := by
  induction n generalizing c with
  | zero => simp [advance] at ok; subst d; rfl
  | succ n ih =>
    cases a : admin c <;> simp [advance,a] at ok
    rw [walk,admin_step f a]
    exact ih ok

def exitCheck (p : Fn) (l : Layout) (h : Hint) : Exit → Bool
  | .jump i => decide (0 < h.skip ∧ h.skip ≤ 4) &&
      (advance h.skip h.tail).any (target p l i)
  | .ret x => decide (h.tail.code = .op (.get x) (.op .ret .stop))
  | .branch x y n _ =>
    match h.tail.code with
    | .op (.get a) (.cond t e k) =>
      let ls := ⟨k,k⟩ :: h.tail.labels
      decide (a = x) && target p l y ⟨t,ls⟩ && target p l n ⟨e,ls⟩
    | _ => false
  | .loop x y n =>
    match h.tail.code with
    | .op (.get a) (.op .eqz (.op (.brIf d) k)) =>
      decide (a = x) && target p l y ⟨k,h.tail.labels⟩ &&
        (jump d h.tail.labels).any (target p l n)
    | _ => false

def exitCost (h : Hint) : Exit → Nat
  | .jump _ => h.skip
  | .loop .. => 3
  | _ => 2

def position (p : Fn) (l : Layout) : Phase → PC
  | .live k => dest p l k
  | _ => ⟨.stop,[]⟩

def project (p : Fn) (l : Layout) (s : State) : VM :=
  image p.slots (position p l s.phase) s

theorem unconditional (f : Body) {p l h i} (ok : exitCheck p l h (.jump i) = true) (r w) :
    walk f h.skip (.live h.tail r [] w) = .live (dest p l i) r [] w := by
  cases a : advance h.skip h.tail <;> simp [exitCheck,a] at ok
  rw [atTarget ok.2]
  exact advance_walk f a r w

theorem conditional (f : Body) {p l h x y n m} (ok : exitCheck p l h (.branch x y n m) = true)
    (r w) (v : Nat) (get : r x = some v) (flag : p.slots[x]? = some 1) :
    walk f 2 (.live h.tail (locals p.slots r) [] w) =
      .live (dest p l (if v = 0 then n else y)) (locals p.slots r) [] w := by
  have read := local_read flag get
  simp only [exitCheck] at ok
  split at ok
  · rename_i a t e k code
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,yes⟩,no⟩ := ok
    rw [show h.tail = ⟨.op (.get a) (.cond t e k),h.tail.labels⟩ from
      congrArg (fun z => PC.mk z h.tail.labels) code]
    by_cases test : v = 0 <;>
      simp [walk,step,action,read,value,test,atTarget yes,atTarget no]
  · contradiction

theorem loop_test (f : Body) {p l h x y n} (ok : exitCheck p l h (.loop x y n) = true)
    (r w) (v : Nat) (get : r x = some v) (flag : p.slots[x]? = some 1) :
    walk f 3 (.live h.tail (locals p.slots r) [] w) =
      .live (dest p l (if v = 0 then n else y)) (locals p.slots r) [] w := by
  have read := local_read flag get
  simp only [exitCheck] at ok
  split at ok
  · rename_i a d k code
    cases j : jump d h.tail.labels <;> simp [j] at ok
    obtain ⟨⟨rfl,yes⟩,no⟩ := ok
    rw [show h.tail = ⟨.op (.get a) (.op .eqz (.op (.brIf d) k)),h.tail.labels⟩ from
      congrArg (fun z => PC.mk z h.tail.labels) code]
    by_cases test : v = 0 <;>
      simp [walk,step,action,read,value,bit,test,branch,j,atTarget yes,atTarget no]
  · contradiction

def ReturnFits (s : State) := ∀ x, s.phase = .done x → x < 2^64

theorem exit_sound (f : Body) {p l h e} (link : exitCheck p l h e = true)
    (types : e.ok p.slots p.blocks.length = true) (s : State) (ok : Clean (finish s e))
    (bound : ReturnFits (finish s e)) :
    walk f (exitCost h e) (image p.slots h.tail s) = project p l (finish s e) := by
  rcases s with ⟨ph,r,w⟩
  cases ph <;> try solve | simp only [project,image,finish,halted]
  cases e with
  | jump i => exact unconditional f link _ _
  | ret x =>
    cases get : r x with
    | none => simp [Clean,finish,get,fault] at ok
    | some v =>
      simp only [Exit.ok,decide_eq_true_eq] at types
      simp only [exitCheck,decide_eq_true_eq] at link
      have read := local_read types get
      rw [show h.tail = ⟨.op (.get x) (.op .ret .stop),h.tail.labels⟩ from
        congrArg (fun z => PC.mk z h.tail.labels) link]
      have small := bound v (by simp [finish,get])
      simp only [exitCost,walk,image,step,action,read,project,finish,get]
      change VM.halt (.returned (word v)) {memory w with log := .returned (word v).toNat::w.log} = _
      rw [exactWord small]
      rfl
  | branch x y n m =>
    cases get : r x with
    | none => simp [Clean,finish,get,fault] at ok
    | some v =>
      simp only [Exit.ok,decide_eq_true_eq] at types
      simp only [project,image,finish,get,position]
      exact conditional f link r _ v get types.1
  | loop x y n =>
    cases get : r x with
    | none => simp [Clean,finish,get,fault] at ok
    | some v =>
      simp only [Exit.ok,decide_eq_true_eq] at types
      simp only [project,image,finish,get,position]
      exact loop_test f link r _ v get types.1

end CodecWasm
