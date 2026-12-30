import ReadHelpers.Commit

namespace ReadHelpers.Output
open CsvRead ReadRuntime

def extend (c : Config) (d : Nat) :=
  drive graph (step c) 28 (3,11) [(2,11),(1,2),(0,1)]
    (if c.arena.growOK then .ready c.bump (c.bump+c.length) (some (d,c.arena.growOK))
      else .error ⟨some (d,c.arena.growOK),none,none⟩) increase.reverse

def request (c : Config) :=
  drive graph (step c) 31 (3,8) [(2,11),(1,2),(0,1)]
    (.measured c.bump (c.bump+c.length) c.arena.size) budget.reverse

def capacity (c : Config) :=
  drive graph (step c) 36 (3,0) [(2,11),(1,2),(0,1)]
    (.endPos c.bump (c.bump+c.length)) roomBefore.reverse
where roomBefore := enter ++ atFn 2 [8,10]

theorem ceiling (n : Nat) :
    n/page + (if n%page == 0 then 0 else 1) = (n+(page-1))/page := by
  simp only [page,beq_iff_eq]
  split <;> omega

variable {c : Config}

theorem request_eq (positive : c.arena.size < c.bump+c.length) :
    request c = extend c (extra c.arena.size (c.bump+c.length)) := by
  have sub : tick graph (step c) (3,8) [(2,11),(1,2),(0,1)]
      (.measured c.bump (c.bump+c.length) c.arena.size) =
      .more (3,9) [(2,11),(1,2),(0,1)]
        (.growth c.bump (c.bump+c.length) (c.bump+c.length-c.arena.size)) := by
    simp [tick,graph,step,Nat.le_of_lt positive,advance]
  rw [request,drive,sub,extra,← ceiling]
  rfl

theorem capacity_eq (c : Config) :
    capacity c = if c.bump+c.length ≤ c.arena.size then issue c none
      else if c.bump+c.length > c.budget then some ⟨.reported clean 500,noRoom⟩
      else request c := by
  let k := c.bump+c.length
  change drive graph (step c) 34 (3,if decide (k ≤ c.arena.size) then 2 else 3)
      [(2,11),(1,2),(0,1)] (if k ≤ c.arena.size then .ready c.bump k none
        else .measured c.bump k c.arena.size) room.reverse = _
  simp only [decide_eq_true_eq,k]
  split
  · rfl
  · change drive graph (step c) 31 (3,if decide (k > c.budget) then 6 else 8)
      [(2,11),(1,2),(0,1)] (.measured c.bump k c.arena.size) budget.reverse = _
    simp only [decide_eq_true_eq,k]
    split <;> rfl

theorem checked (p : c.bump < word) (n : c.length < word) :
    execute c = if c.bump+c.length ≥ word then some ⟨.reported clean 500,tooBig⟩
      else capacity c := by
  let x := c.bump % word
  let y := c.length % word
  change drive graph (step c) 41 (2,4) [(1,2),(0,1)]
    (if x+y < word then .endPos x (x+y) else .error clean)
    [(2,3),(2,2),(2,1),(2,0),(1,1),(1,0),(0,0)] = _
  simp only [x,y,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt n]
  by_cases ok : c.bump+c.length < word
  · rw [if_pos ok,if_neg (Nat.not_le.mpr ok)]
    rfl
  · rw [if_neg ok,if_pos (Nat.le_of_not_lt ok)]
    rfl

theorem complete (p : c.bump < word) (n : c.length < word) :
    execute c = some (normal c) := by
  rw [checked p n,capacity_eq]
  simp only [normal]
  split
  · rfl
  next no =>
    have small := Nat.lt_of_not_ge no
    split
    · exact committed _ small
    next need =>
      split
      · rfl
      · rw [request_eq (Nat.lt_of_not_ge need)]
        unfold extend
        cases g : c.arena.growOK
        · rfl
        · exact committed (some (_,true)) small

theorem threshold (p : c.bump < word) (n : c.length < word) (fuel : Nat) :
    execute c fuel = if (normal c).blocks.length ≤ fuel then some (normal c) else none :=
  exact_steps (complete p n) fuel

end ReadHelpers.Output
