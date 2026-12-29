import StreamCursor.Machine
namespace StreamCursor
open StreamLine StreamBudget StreamController

def mode (b : Nat) (cancel : Bool) : Online.Meter :=
  if cancel then .settling b else .active b

/-- Hide only unreachable continuation data, never effects, budgets or outcomes. -/
inductive Align : Reg → Online.Frame → Prop where
  | ready (n t b) : Align (.normal (.ready n t),b) (.ready n t,.active b)
  | pending (n t c b) : Align (.normal (.pending n t c),b) (.pending n t c,mode b c)
  | held (n t c b) : Align (.normal (holder n c t),b) (.held n t c,mode b c)
  | stop (x b c) : Align (.normal (.stop x),b) (.stop x,mode b c)
  | low (s b) : Align (.exhausted,b) (s,.exhausted b)

inductive Paired : Option Action → Option (Event × Online.Frame × List Call) → Prop where
  | reject : Paired none none
  | emit {x r f cs} (a : Align r f) : Paired (some (x,r,cs)) (some (x,f,cs))

theorem closed {g : Guest} (p rest b c) : dispatch g p rest (.exhausted,b) c = none := by
  cases c <;> rfl

theorem paid_next (xs b) : b - (predict xs b).paid = (predict xs b).remaining := by
  unfold predict
  split <;> simp

theorem resume_ok (n b t c ok) :
    Align (.normal (settleAt n c ok (if c then none else t)),b)
      (settle n t c ok,mode b c) := by
  cases c <;> cases ok <;> cases t
  all_goals first | exact Align.stop .. | exact Align.ready ..

theorem write_next (buf f xs) :
    some (advanceWrite buf f xs.length) = advance (.write buf f) xs := by
  simp only [advance,advanceWrite,List.isEmpty_iff,List.length_eq_zero_iff.symm,List.length_drop]
  by_cases small : xs.length < buf.length
  · rw [if_pos small, if_neg (by omega)]
  rw [if_neg small,if_pos (show buf.length - xs.length = 0 by omega)]

variable {i : Image} {e : Engine} {p : Policy} {m : Memory}

def branch (g : Guest) (p : Policy) (f : Online.Frame) (m : Memory) (c : Pulse) :
    Option (Event × Online.Frame × List Call) := do
  let x ← select p m f.1 c
  let (u,cs) ← Online.feed p g f x
  return (x,u,cs)

theorem branch_eq (v : checked i = true) (a : Granted p) (f c) :
    act (invoke i e) p f m c = branch (invoke i e) p f m c := by
  unfold act branch
  simp [guard,a,submitted v a]

end StreamCursor
