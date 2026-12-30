import ReadRuntime.Heap
namespace ReadRuntime
open CsvRead

/-- The real output check uses the current page count. The partial
    memory tracks specified bytes only. Growth alone does not assign
    values to unspecified locations in this projection. -/
def extractAt (pages : Nat) (m : Memory) : Stop → Option Outcome
  | .exhausted => some .fuel
  | .result v => do
    if v < 0 then return .hostError (-v).toNat
    let p := v.toNat / word
    let n := v.toNat % word
    if n = 0 then return .ok []
    guard (n ≤ fileLimit ∧ p+n ≤ pages*page)
    return .ok (← copyOut m p n)

variable {h : Host} {r : Request} {m : Memory} {b p : Nat} {xs : Bytes}

theorem fits_output {pages} (fit : p + xs.length ≤ pages*page)
    (room : p + xs.length ≤ memoryLimit) (lim : xs.length ≤ fileLimit) :
    extractAt pages m (expected .csv p b xs).stop =
      extract m (expected .csv p b xs).stop := by
  by_cases pay : xs.length < b
  · have sub : before .csv xs <+: xs := List.takeWhile_prefix _
    have small := sub.length_le
    have bound := Nat.le_trans small lim
    obtain ⟨eq,lo,_,hi,low⟩ := abi (p:=p) (by omega) bound
    rw [eq] at lo hi low
    have ok : p + (before .csv xs).length ≤ pages * page := by omega
    have enough : p + (before .csv xs).length ≤ memoryLimit := by omega
    simp [extractAt,extract,expected,pay,Int.not_lt.mpr lo,hi,low,bound,ok,enough]
  · simp [expected,pay,extractAt,extract]

def after (h : Host) (r : Request) (m : Memory) :=
  (initial h r m).apply (path h r).exit.journal

theorem physical (pos : Placed h.arena r m)
    (cat : r.category = true) (stable : Stable (h.world r) r)
    (data : (path h r).exit.result = .data p xs) :
    p + xs.length ≤ (after h r m).pages * page ∧
    (after h r m).pages ≤ 256 ∧ (after h r m).bump = p + xs.length ∧
    (after h r m).memory = install m p xs := by
  obtain ⟨rfl,_,⟨s,o,allowed,read⟩,lim,written⟩ :=
    (delivered stable).mp ⟨_,mediation cat h,data⟩
  have tx : h.fetch o.path = .complete o xs := read
  rw [status allowed.decoded allowed.resolved ((allows_iff ..).mpr allowed.root) tx] at written
  have room := space allowed.bounded lim
  have can := capacity (a:=h.arena) pos.limit room
  have endState := post (a:=h.arena) m xs room
  have set : (allocate h.arena r.bump xs.length).set ≠ none := by
    intro no
    simp [Allocation.status,no] at written
  unfold after
  rw [writeback m allowed tx lim]
  refine ⟨can.2.2.1 set,can.2.1,?_,?_⟩
  · simpa only [written,reduceCtorEq,if_false] using endState.1
  · simpa only [written,if_true] using endState.2

theorem destination (pos : Placed h.arena r m)
    (cat : r.category = true) (stable : Stable (h.world r) r)
    (data : (path h r).exit.result = .data p xs) :
    Holds (after h r m).memory p xs ∧ Holds (after h r m).memory 1024 r.input ∧
    ∀ a, a < p ∨ p + xs.length ≤ a → (after h r m).memory a = m a := by
  have eq := (physical pos cat stable data).2.2.2
  have origin := (placed (mediation cat h) data).1
  rw [eq,origin]
  exact ⟨initialized _ _ _,path_preserved r m xs pos.path,CsvRead.unchanged _ _ _⟩

end ReadRuntime
