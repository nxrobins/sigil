import ReadStartup.Callback

namespace ReadStartup
open ReadRuntime CsvRead

/-- Responses to the individual startup calls. Later response allocation
    uses a separate Host. The two page counts will be linked by the proof. -/
structure Writes where
  grow : Bool := true
  set : Bool := true
  copy : Bool := true
  deriving DecidableEq, Repr

def fresh (w : Writes) : Arena := ⟨1,w.grow,w.set,w.copy⟩

def reserve (w : Writes) (n : Nat) := allocate (fresh w) 1024 n

def Fits (w : Writes) (n : Nat) :=
  1024+n ≤ memoryLimit ∧ (1024+n ≤ page ∨ w.grow = true) ∧ w.set = true ∧ w.copy = true

theorem fits_iff (w n) :
    (reserve w n).status = .written ↔ Fits w n := by
  by_cases room : 1024+n ≤ memoryLimit
  · rw [reserve,status_ok room]
    simp [Fits,fresh,Arena.size,room]
  · have no : ¬1024+n ≤ (fresh w).size := by
      simp only [fresh,Arena.size,page,memoryLimit] at *
      omega
    simp [Fits,reserve,allocate,no,room,Nat.lt_of_not_ge room,Allocation.status]

/-- Zero backing for in-range reads. Bounds are checked separately against
    pages. This total backing does not confer additional readable bytes. -/
def blank : Memory := fun _ => some 0
def empty : Heap := ⟨1,1024,blank⟩
def journal (w : Writes) (r : Request) := (reserve w r.input.length).changes 1024 r.input
def prepared (w r) := empty.apply (journal w r)
def connected (h : Host) (w : Writes) (r : Request) : Host :=
  {h with arena := {h.arena with pages := (prepared w r).pages}}

theorem applied (w r) :
    let s := reserve w r.input.length
    prepared w r = ⟨s.pages (fresh w),s.bump 1024 r.input.length,s.memory blank 1024 r.input⟩ := by
  unfold prepared journal reserve
  generalize allocate (fresh w) 1024 r.input.length = s
  rcases s with ⟨g,u,t⟩
  cases g <;> try rename_i pair; rcases pair with ⟨n,b⟩; cases b
  all_goals cases u <;> cases t <;> simp [Allocation.changes,Allocation.pages,
    Allocation.bump,Allocation.memory,Heap.apply,empty,fresh]
  all_goals repeat' split
  all_goals simp_all [Heap.update]

variable {w : Writes} {r : Request}

theorem no_space (bad : memoryLimit < r.bump) : journal w r = [] := by
  have no : ¬ 1024+r.input.length ≤ (fresh w).size := by
    simp only [Request.bump,fresh,Arena.size,page,memoryLimit] at *
    omega
  simp only [Request.bump] at bad
  simp [journal,reserve,allocate,bad,no,Allocation.changes]

theorem snapshot (room : r.bump ≤ memoryLimit) :
    let s := reserve w r.input.length
    prepared w r = ⟨s.pages (fresh w),
      if s.status = .unavailable then 1024 else r.bump,
      if s.status = .written then install blank 1024 r.input else blank⟩ := by
  have h := post (a:=fresh w) blank r.input (show 1024+r.input.length ≤ memoryLimit from room)
  rw [applied]
  dsimp only [reserve] at *
  rw [h.1,h.2]
  rfl

theorem failure (bad : (reserve w r.input.length).status = .afterBump) :
    (prepared w r).bump = r.bump ∧ (prepared w r).memory = blank := by
  by_cases room : r.bump ≤ memoryLimit
  · simp [snapshot room,bad]
  · have none := no_space (w:=w) (Nat.lt_of_not_ge room)
    unfold journal Allocation.changes at none
    unfold Allocation.status at bad
    split at bad
    · contradiction
    simp_all

theorem placed (h) (ok : Fits w r.input.length) :
    let x := prepared w r
    x.bump = r.bump ∧ Placed (connected h w r).arena r x.memory := by
  have done := (fits_iff w _).mpr ok
  have cap := capacity (a:=fresh w) (show 1 ≤ 256 by decide) ok.1
  have wrote : (reserve w r.input.length).set ≠ none := by
    intro missing
    simp [Allocation.status,missing] at done
  simp only [connected,snapshot ok.1,done,reduceCtorEq,if_false,if_true]
  exact ⟨trivial,cap.2.1,cap.2.2.1 wrote,initialized _ _ _⟩

end ReadStartup
