import HttpShim.Witness

namespace DirectoryHost
abbrev Bytes := CsvRead.Bytes
abbrev Path := CsvRead.Path

def replacement : Bytes := [239,191,189]

def cont (c : UInt8) : Bool := 128 ≤ c && c < 192

def second (a b : UInt8) : Bool :=
  cont b && (a != 224 || b >= 160) && (a != 237 || b < 160) &&
  (a != 240 || b >= 144) && (a != 244 || b < 144)

/-- Additional bytes consumed after the lead and whether this is a
    scalar. A broken sequence leaves the first unrelated byte for the
    next step. Truncation consumes the whole remaining valid prefix. -/
def span (a : UInt8) (tail : Bytes) : Nat × Bool :=
  if a < 128 then (0,true) else
  if a < 194 || a > 244 then (0,false) else
  match tail with
  | [] => (0,false)
  | b::bs =>
    if !second a b then (0,false) else
    if a < 224 then (1,true) else
    match bs with
    | [] => (1,false)
    | c::cs =>
      if !cont c then (1,false) else
      if a < 240 then (2,true) else
      match cs with
      | [] => (2,false)
      | d::_ => if cont d then (3,true) else (2,false)

theorem span_bound (a bs) :
    (span a bs).1 ≤ bs.length ∧ ((span a bs).2 = false → (span a bs).1 ≤ 2) := by
  unfold span
  (repeat' split) <;> simp <;> omega

def piece (a : UInt8) (bs : Bytes) :=
  if (span a bs).2 then a :: bs.take (span a bs).1 else replacement

def loss : Bytes → Bytes
  | [] => []
  | a::bs => piece a bs ++ loss (bs.drop (span a bs).1)
termination_by bs => bs.length
decreasing_by simp; omega

theorem loss_size (xs : Bytes) :
    xs.length ≤ (loss xs).length ∧ (loss xs).length ≤ 3 * xs.length := by
  induction xs using loss.induct with
  | case1 => simp [loss]
  | case2 a bs ih =>
    obtain ⟨small,bad⟩ := span_bound a bs
    simp only [List.length_drop] at ih
    rw [loss,List.length_append,List.length_cons,piece]
    split
    · rw [List.length_cons,List.length_take_of_le small]; omega
    · simp only [replacement,List.length_cons,List.length_nil]
      have := bad (by simp_all)
      omega

theorem preserved (xs : Bytes) (h : ∀ a ∈ xs, a < 128) : loss xs = xs := by
  induction xs with
  | nil => rw [loss]
  | cons a bs ih =>
    have ok : span a bs = (0,true) := if_pos (h a (by simp))
    rw [loss,piece,ok]
    simp [ih (fun x mem => h x (by simp [mem]))]

end DirectoryHost
