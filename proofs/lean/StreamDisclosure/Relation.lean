import StreamDisclosure.ReadBoundary
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

theorem through_take (xs : Bytes) (k : Nat) :
    through (xs.take k) = (through xs).take k := by
  induction xs generalizing k with
  | nil => simp [through]
  | cons x xs ih =>
    cases k with
    | zero => simp [through]
    | succ k =>
      by_cases h : x = 10 <;> simp [through,h,ih]

theorem through_skip (xs : Bytes) (k : Nat) (clear : 10 ∉ xs.take k) :
    through (xs.drop (xs.take k).length) = (through xs).drop k := by
  by_cases h : k ≤ xs.length
  · have acc := through_clear clear (xs.drop k)
    rw [List.take_append_drop] at acc
    rw [List.length_take,Nat.min_eq_left h,acc]
    exact (List.drop_append_of_le_length (by simp;omega : k ≤ (xs.take k).length) |>.trans
      (by simp [List.drop_eq_nil_of_le (by simp [Nat.min_le_left] : (xs.take k).length ≤ k)])).symm
  simp [List.take_of_length_le (by omega : xs.length ≤ k),through,
    List.drop_eq_nil_of_le (Nat.le_trans (through_prefix xs).length_le (by omega) :
      (through xs).length ≤ k)]

theorem same_sample {xs ys : Bytes} (line : through xs = through ys) (b) :
    predict xs b = predict ys b := by
  have hit : 10 ∈ xs ↔ 10 ∈ ys := by rw [←through_lf xs,←through_lf ys,line]
  have cost : demand xs = demand ys := by simp only [demand,Tight.cost_exact,line,hit]
  simp only [predict,cost,line]

/-- A task can still request a read exactly when its line has not ended. -/
def onward : Task → Prop
  | .start | .read => True
  | .write _ found => found = false
  | _ => False

def later : Option Task → Prop
  | none => False
  | some t => onward t

def needs : Result → Prop
  | .normal (.ready _ t) | .normal (.pending _ t _) => onward t
  | .normal (.held _ t false) => later t
  | _ => False

structure Sync (xs ys : Bytes) (r : Reg) (d f : Ports) : Prop where
  writer : d.wr = f.wr
  sink : d.output = f.output
  line : needs r.1 → through (xs.drop d.rd) = through (ys.drop f.rd)

inductive Step (xs ys : Bytes) (d f : Ports) : Option Action → Option Action → Prop where
  | refused : Step xs ys d f none none
  | move {x y r ls rs} : Sync xs ys r (d.commit x) (f.commit y) →
      Step xs ys d f (some (x,r,ls)) (some (y,r,rs))

end StreamDisclosure
