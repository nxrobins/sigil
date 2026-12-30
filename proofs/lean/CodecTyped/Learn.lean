import CodecTyped.Clauses

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def complement : Binary → Nat
  | .lt => 16 | .ge => 4 | .eq => 20 | .le => 18 | .gt => 17
  | _ => 0

def gain (k : Key) (op : Binary) (n v : Nat) : Facts :=
  if op.type = 1 then [(k,if v = 0 then complement op else op.tag,n)] else []

def learn (v : Nat) : Expr → Facts
  | .bin op (.get k _) (.num n) => gain k op n v
  | _ => []

theorem gained {x n v op} (k : Key) (h : compute op x n = some v) {s : State}
    (eq : s.regs k.slot = some x) : Holds s (gain k op n v) := by
  intro i _ p mem
  unfold gain at mem
  split at mem
  · rename_i ty
    simp only [List.mem_singleton] at mem
    subst p
    refine ⟨x,eq,?_⟩
    have small : x < 2^63 ∧ n < 2^63 := by
      by_cases a : x < 2^63 ∧ n < 2^63
      · exact a
      simp [compute,guard,a] at h
      contradiction
    cases op <;> simp [Binary.type] at ty
    all_goals
      simp [compute,guard,small] at h
      subst v
      split <;> simp [satisfies,complement,Binary.tag] <;> omega
  simp at mem

theorem compared (t : Tool) (s : State) (k : Key) (op : Binary) (n v : Nat)
    (i : Nat)
    (h : (eval t s [.lit 5 n,.bin op 1 k.slot 5]).phase = .live i)
    (eq : (eval t s [.lit 5 n,.bin op 1 k.slot 5]).regs 1 = some v) :
    Holds (eval t s [.lit 5 n,.bin op 1 k.slot 5]) (gain k op n v) := by
  rcases s with ⟨p,r,w⟩
  have ne : k.slot ≠ 5 := by unfold Key.slot; omega
  have ne' : k.slot ≠ 1 := by unfold Key.slot; omega
  cases p <;> try contradiction
  rename_i pc
  by_cases small : n < 2^63
  · cases arg : r k.slot with
    | none => simp [eval,perform,act,evaluate,put,ne,small,arg,fault] at h
    | some x =>
      cases val : compute op x n with
      | none => simp [eval,perform,act,evaluate,put,ne,small,arg,val,fault] at h
      | some q =>
        simp [eval,perform,act,evaluate,put,ne,small,arg,val] at eq
        subst v
        exact gained k val (by simp [eval,perform,act,evaluate,put,ne,ne',small,arg,val])
  simp [eval,perform,act,evaluate,small,fault] at h

theorem learned {t s e i v} (h : (eval t s (value 0 e)).phase = .live i)
    (eq : (eval t s (value 0 e)).regs (Expr.place 0 e) = some v) :
    Holds (eval t s (value 0 e)) (learn v e) := by
  unfold learn
  split
  · exact compared _ _ _ _ _ _ _ h eq
  exact holds_empty _

theorem merged {s f g} (h : Holds s f) (k : Holds s g) : Holds s (f++g) := by
  intro i live p mem
  rcases List.mem_append.mp mem with m|m
  · exact h i live p m
  exact k i live p m

end Codec.Typed
