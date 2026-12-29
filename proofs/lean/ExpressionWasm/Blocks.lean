import ExpressionWasm.Span

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open BufferWasm (exit_small)

def Ready (P : Store → Prop) (s : State) :=
  P (memory s.world) ∧ s.world.heap.top ≤ 65536 ∧ ¬Failed s

theorem segments {P ts} (ops : List Op) (types : ops.all (opOK ts) = true)
    (pc : PC) (s : State) (ready : ∀ n, Ready P ((ops.take n).foldl exec s)) :
    Span P (ops.flatMap emit).length (image ts (codeFor ops pc) s)
      (image ts pc (ops.foldl exec s)) := by
  induction ops generalizing s with
  | nil =>
    refine ⟨rfl, fun i _ => ?_⟩
    have hi : i = 0 := Nat.eq_zero_of_le_zero ‹_›
    rw [hi,walk,image_store]
    exact (ready 0).1
  | cons op ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at types
    have a : Ready P s := ready 0
    have b : Ready P (exec s op) := ready 1
    rw [List.flatMap_cons,List.length_append,code_cons,List.foldl_cons]
    refine Span.join (v := image ts (codeFor ops pc) (exec s op)) ?_
      (ih types.2 _ (fun n => ready (n+1)))
    refine single (segment_sound types.1 _ s a.2.1 b.2.2) ?_ ?_ ?_
    · rw [image_store,image_store]; exact op_small s op
    · rw [image_store]; exact a.1
    · rw [image_store]; exact b.1

def cost (b : Block) (h : Hint) (s : State) :=
  (b.ops.flatMap emit).length + exitCost h b.exit (b.ops.foldl exec s)

-- Individual ceilings on the emitted paths. Any new shape still
-- has to pass the same bound for every block, reachable or not.
def ceiling (p : Program) := if p.slots.length ≤ 120 then 42 else 504

def checkBlock (p : Program) (l : Layout) (i : Nat) : Bool :=
  match p.blocks[i]?,l[i]? with
  | some b,some h =>
    b.ops.all (opOK p.slots) && b.exit.ok p.slots p.blocks.length &&
      exitCheck p l h b.exit && decide ((b.ops.flatMap emit).length + exitMax h b.exit ≤ ceiling p)
  | _,_ => false

def verify (p : Program) (l : Layout) (b : Body) : Bool :=
  decide (p.slots = .num :: .num :: p.slots.drop 2 ∧
    b.locals = (p.slots.drop 2).map kind ∧ l.length = p.blocks.length) &&
    target p l 0 ⟨b.code,[]⟩ && (List.range p.blocks.length).all (checkBlock p l)

def ticks (p : Program) (l : Layout) (s : State) : Nat :=
  match s.phase with
  | .live i =>
    match p.blocks[i]?,l[i]? with
    | some b,some h => cost b h s
    | _,_ => 0
  | _ => 0

theorem entry {p l b} (ok : verify p l b = true) (xs budget) :
    beginAt b xs budget = project p l (start xs budget) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tys,ls,_⟩,code⟩,_⟩ := ok
  simp only [beginAt,project,start,position,image,reached code,ls,initial_locals,initial_store]
  rw [←tys]

theorem one_block {p l b P} (ok : verify p l b = true) (s : State)
    (ready : ∀ n, Ready P (atOp p s n))
    (endOk : Ready P (tick p false s)) :
    ticks p l s ≤ ceiling p ∧ Span P (ticks p l s) (project p l s)
      (project p l (tick p false s)) := by
  rcases s with ⟨ph,r,w⟩
  cases ph with
  | live i =>
    have valid := endOk.2.2
    cases get : p.blocks[i]? with
    | none => simp [tick,get,Failed,invalid] at valid
    | some blk =>
      have mem : i < p.blocks.length := List.getElem?_eq_some_iff.mp get |>.choose
      have linked := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2) i
        (List.mem_range.mpr mem)
      cases hint : l[i]? <;> simp only [checkBlock,get,hint] at linked
      · contradiction
      rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at linked
      obtain ⟨⟨⟨types,term⟩,exitLink⟩,bound⟩ := linked
      simp only [atOp,get] at ready
      simp only [tick,get,unitStep] at endOk ⊢
      have full := ready blk.ops.length
      rw [List.take_length] at full
      have here : dest p l i = codeFor blk.ops h.tail := by simp [dest,atBlock,get,hint]
      simp only [ticks,get,hint]
      refine ⟨Nat.le_trans (Nat.add_le_add_left (exit_bound ..) _) bound,?_⟩
      have startEq : project p l ⟨.live i,r,w⟩ =
          image p.slots (codeFor blk.ops h.tail) ⟨.live i,r,w⟩ :=
        congrArg (fun pc => image p.slots pc ⟨.live i,r,w⟩) here
      rw [startEq]
      refine (segments _ types h.tail _ ready).join ?_
      refine single (exit_sound exitLink term _ endOk.2.2) ?_ ?_ ?_
      · unfold project; rw [image_store,image_store]; exact exit_small _ _
      · rw [image_store]; exact full.1
      · unfold project; rw [image_store]; exact endOk.1
  | _ =>
    refine ⟨Nat.zero_le _,rfl,fun i hi => ?_⟩
    have hi' : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [hi',walk,project,image_store]
    exact endOk.1

theorem partial_span {P ts} (ops : List Op) (types : ops.all (opOK ts) = true)
    (pc : PC) (s : State) (ready : ∀ n, Ready P ((ops.take n).foldl exec s)) (n : Nat) :
    let m := ((ops.take n).flatMap emit).length
    m ≤ (ops.flatMap emit).length ∧ (walk m (image ts (codeFor ops pc) s)).store =
      memory ((ops.take n).foldl exec s).world := by
  have good : (ops.take n).all (opOK ts) = true :=
    List.all_eq_true.mpr fun o mem => List.all_eq_true.mp types o (List.mem_of_mem_take mem)
  have cut := segments _ good (codeFor (ops.drop n) pc) s
    (P := P) (fun i => by rw [List.take_take]; exact ready _)
  have divide : codeFor (ops.take n) (codeFor (ops.drop n) pc) = codeFor ops pc := by
    have add (a b : List Op) : codeFor a (codeFor b pc) = codeFor (a++b) pc := by
      simp [codeFor,prepend,List.flatMap_append,List.foldr_append]
    rw [add,List.take_append_drop]
  have eq := cut.1
  rw [divide] at eq
  refine ⟨?_,by rw [eq,image_store]⟩
  have split : (ops.flatMap emit).length = ((ops.take n).flatMap emit).length +
      ((ops.drop n).flatMap emit).length := by
    rw [←List.length_append,←List.flatMap_append,List.take_append_drop]
  rw [split]
  omega

def elapsed (p : Program) (s : State) (n : Nat) : Nat :=
  match s.phase with
  | .live i => match p.blocks[i]? with
    | some blk => ((blk.ops.take n).flatMap emit).length
    | none => 0
  | _ => 0

theorem reverse_block {p l b P} (ok : verify p l b = true) (s : State)
    (ready : ∀ n, Ready P (atOp p s n)) (n : Nat) :
    elapsed p s n ≤ ticks p l s ∧ (walk (elapsed p s n) (project p l s)).store = memory (atOp p s n).world := by
  rcases s with ⟨ph,r,w⟩
  cases ph with
  | live i =>
    cases get : p.blocks[i]? with
    | none => simp [elapsed,get,walk,project,image_store,atOp,invalid]
    | some blk =>
      have mem : i < p.blocks.length := List.getElem?_eq_some_iff.mp get |>.choose
      have linked := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2) i
        (List.mem_range.mpr mem)
      cases hint : l[i]? <;> simp only [checkBlock,get,hint] at linked
      · contradiction
      rename_i h
      simp only [Bool.and_eq_true] at linked
      simp only [atOp,get] at ready ⊢
      obtain ⟨bound,eq⟩ := partial_span _ linked.1.1.1 h.tail _ ready n
      have here : dest p l i = codeFor blk.ops h.tail := by simp [dest,atBlock,get,hint]
      refine ⟨?_,?_⟩
      · simp only [ticks,get,hint,cost,elapsed]; omega
      · simp only [project,position,here,elapsed,get]; exact eq
  | _ => exact ⟨Nat.zero_le _,rfl⟩


end ExpressionWasm
