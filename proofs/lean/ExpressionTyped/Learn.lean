import ExpressionTyped.Clauses

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def complement : Binary → Nat
  | .lt => 16 | .eq => 20 | .gt => 17
  | _ => 0

def gain (k : Key) (op : Binary) (n : Nat) (v : Word) : Facts :=
  if op.type = 1 then [(k,if v = 0 then complement op else op.tag,n)] else []

def learn (v : Word) : Expr → Facts
  | .bin op (.get k _) (.num n) => gain k op n v
  | _ => []

theorem gained {x n v op} (k : Key) (h : compute op x (word n) = some v) {s : State}
    (eq : s.regs k.slot = some x) : Holds s (gain k op n v) := by
  intro i _ p mem
  unfold gain at mem
  split at mem
  · rename_i ty
    simp only [List.mem_singleton] at mem
    subst p
    refine ⟨x,eq,?_⟩
    cases op <;> simp [Binary.type] at ty
    all_goals
      simp only [compute,Bin.eval,Extra.eval,Option.some.injEq] at h
      split at h <;> subst v
      all_goals simp_all [satisfies,complement,Binary.tag]
  simp at mem

theorem binary_step (pc r w dst a b op) :
    exec ⟨.live pc,r,w⟩ (emitOp dst a b op) =
      match (r a).bind fun x => (r b).bind fun y => compute op x y with
      | some z => ⟨.live pc,put r dst z,w⟩
      | none => ⟨.invalid,r,w⟩ := by
  cases op <;> simp only [emitOp,exec,BufferCore.exec,extraValue,compute] <;>
    cases r a <;> cases r b <;> rfl

theorem compared (s : State) (k : Key) (op : Binary) (n : Nat) (v : Word)
    (i : Nat)
    (h : (eval s [.base (.lit 5 (word n)),emitOp 1 k.slot 5 op]).phase = .live i)
    (eq : (eval s [.base (.lit 5 (word n)),emitOp 1 k.slot 5 op]).regs 1 = some v) :
    Holds (eval s [.base (.lit 5 (word n)),emitOp 1 k.slot 5 op]) (gain k op n v) := by
  rcases s with ⟨p,r,w⟩
  have ne : k.slot ≠ 5 := by unfold Key.slot; omega
  have ne' : k.slot ≠ 1 := by unfold Key.slot; omega
  cases p <;> try (cases op <;> contradiction)
  rename_i pc
  have first : exec ⟨.live pc,r,w⟩ (.base (.lit 5 (word n))) =
      ⟨.live pc,put r 5 (word n),w⟩ := rfl
  simp only [eval,List.foldl_cons,List.foldl_nil,first,binary_step,BufferCore.put,ne,
    ↓reduceIte] at h eq ⊢
  cases arg : r k.slot with
  | none => simp [arg] at h
  | some x =>
    cases val : compute op x (word n) with
    | none => simp [arg,val] at h
    | some q =>
      simp [arg,val,BufferCore.put] at eq
      subst v
      exact gained k val (by simp [val,BufferCore.put,ne,ne',arg])

theorem learned {s e i v} (h : (eval s (value 0 e)).phase = .live i)
    (eq : (eval s (value 0 e)).regs (Expr.place 0 e) = some v) :
    Holds (eval s (value 0 e)) (learn v e) := by
  unfold learn
  split
  · exact compared _ _ _ _ _ _ h eq
  exact holds_empty _

theorem merged {s f g} (h : Holds s f) (k : Holds s g) : Holds s (f++g) := by
  intro i live p mem
  rcases List.mem_append.mp mem with m|m
  · exact h i live p m
  exact k i live p m

end ExpressionTyped
