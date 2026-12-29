import ExpressionTyped.Rename
import ExpressionTyped.Learn

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

structure Point where
  cursor : Cursor
  bindings : Links
  facts : Facts
deriving DecidableEq, Repr

abbrev Layout := List Point

def args : Links := [(Key.id_input_ptr.slot,0),(Key.id_input_len.slot,1)]

def lands (l : Layout) (b : Links) (fs : Facts) (i : Nat) (c : Cursor) : Bool :=
  match l[i]? with
  | some p => decide (p.cursor = c) && p.bindings.all (fun x => decide (x ∈ b)) &&
      p.facts.all (fun x => decide (x ∈ fs))
  | none => false

def transfer (l : Layout) (b : Links) (fs : Facts) : Control → Exit → Bool
  | .ret e,.ret j => decide ((e.place 0,j) ∈ b)
  | .jump c,.jump i => lands l b fs i c
  | .branch e y n,.branch i j k _ =>
    decide ((e.place 0,i) ∈ b) && lands l b (fs ++ learn 1 e) j y &&
      lands l b (fs ++ learn 0 e) k n
  | .loop e y n,.loop i j k =>
    decide ((e.place 0,i) ∈ b) && lands l b fs j y && lands l b fs k n
  | _,_ => false

def checked (l : Layout) (p : Point) (z : Expressions.Air.Block) :=
  let a := pending p.cursor
  valid p.facts a.actions a.exit &&
    (line p.bindings a.events z.meter.ops).any (fun b => transfer l b (after p.facts a.events) a.exit z.exit)

def validates (p : Program) (fn : Expressions.Air.Program) (l : Layout) :=
  decide (l[0]? = some ⟨[.code p.main],args,[]⟩) &&
    (List.range l.length).all fun i =>
      match l[i]?,fn.blocks[i]? with
      | some pt,some z => checked l pt z
      | _,_ => false

theorem linked {p fn l} {pt : Point} {i : Nat} (chk : validates p fn l = true)
    (read : l[i]? = some pt) :
    ∃ (z : Expressions.Air.Block) (b : Links), fn.blocks[i]? = some z ∧
      valid pt.facts (pending pt.cursor).actions (pending pt.cursor).exit = true ∧
      line pt.bindings (pending pt.cursor).events z.meter.ops = some b ∧
      transfer l b (after pt.facts (pending pt.cursor).events) (pending pt.cursor).exit z.exit = true := by
  have lt : i < l.length := by
    by_cases h : l.length ≤ i
    · rw [List.getElem?_eq_none h] at read
      contradiction
    omega
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp chk).2 i (List.mem_range.mpr lt)
  cases fetch : fn.blocks[i]? with
  | none => simp [read,fetch] at h
  | some z =>
    cases word : line pt.bindings (pending pt.cursor).events z.meter.ops <;>
      simp [checked,read,fetch,word] at h
    exact ⟨_,_,rfl,h.1,word,h.2⟩

inductive Aligned (l : Layout) : Machine → State → Prop where
  | live {p : Point} {i : Nat} {v r} (w : World) (read : l[i]? = some p) (slots : Linked p.bindings v r)
      (facts : Holds ⟨.live 0,v,w⟩ p.facts) :
      Aligned l ⟨p.cursor,⟨.live 0,v,w⟩⟩ ⟨.live i,r,w⟩
  | dead {ph v r c} (w : World) (stop : ∀ i, ph ≠ .live i) :
      Aligned l ⟨c,⟨ph,v,w⟩⟩ ⟨ph,r,w⟩

theorem launch {p fn l} (chk : validates p fn l = true) (xs b) :
    Aligned l (start p xs b) (BufferCore.start xs b) := by
  have first : l[0]? = some ⟨[.code p.main],args,[]⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp chk).1
  refine .live _ first ?_ (holds_empty _)
  intro k j mem
  simp only [args,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq <;> cases eq <;> rfl

theorem move {l v r w b fs c i} (rel : Linked b v r) (facts : Holds ⟨.live 0,v,w⟩ fs)
    (ok : lands l b fs i c = true) :
    Aligned l ⟨c,⟨.live 0,v,w⟩⟩ ⟨.live i,r,w⟩ := by
  unfold lands at ok
  split at ok
  · rename_i p read
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    rw [←ok.1.1]
    exact .live w read (fun x y h => rel x y (ok.1.2 _ h)) (fewer facts (fun _ h => ok.2 _ h))
  contradiction

end ExpressionTyped
