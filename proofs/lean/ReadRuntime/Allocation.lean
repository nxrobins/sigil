import ReadRuntime.Buffer

namespace ReadRuntime
open CsvRead

/-- A missing observation means the call was never made. A successful
    growth is still visible when setting the global or copying fails. -/
structure Allocation where
  grew : Option (Nat × Bool)
  set : Option Bool
  wrote : Option Bool
  deriving DecidableEq, Repr

def Allocation.status (s : Allocation) : Storage :=
  if s.set != some true then .unavailable
  else if s.wrote == some true then .written else .afterBump

def Allocation.pages (s : Allocation) (a : Arena) : Nat :=
  match s.grew with
  | some (k,true) => a.pages + k
  | _ => a.pages

def Allocation.bump (s : Allocation) (p n : Nat) :=
  if s.set == some true then p+n else p

def Allocation.memory (s : Allocation) (m : Memory) (p : Nat) (xs : Bytes) :=
  if s.wrote == some true then install m p xs else m

def commit (a : Arena) (g : Option (Nat × Bool)) : Allocation :=
  ⟨g,some a.setOK,if a.setOK then some a.copyOK else none⟩

def allocate (a : Arena) (p n : Nat) : Allocation :=
  let last := p+n
  if last ≥ word then ⟨none,none,none⟩
  else if last ≤ a.size then commit a none
  else if last > memoryLimit then ⟨none,none,none⟩
  else
    let pages := extra a.size last
    if a.growOK then commit a (some (pages,true))
    else ⟨some (pages,false),none,none⟩

variable {a : Arena} {p n : Nat}

theorem choices (room : p+n ≤ memoryLimit) :
    allocate a p n =
      if p+n ≤ a.size then commit a none
      else if a.growOK then commit a (some (extra a.size (p+n),true))
      else ⟨some (extra a.size (p+n),false),none,none⟩ := by
  have small : ¬ p+n ≥ word := by unfold memoryLimit word at *; omega
  simp [allocate,small,Nat.not_lt.mpr room]

theorem capacity (limit : a.pages ≤ 256) (room : p+n ≤ memoryLimit) :
    let s := allocate a p n
    a.pages ≤ s.pages a ∧ s.pages a ≤ 256 ∧
    (s.set ≠ none → p+n ≤ s.pages a * page) ∧
    (∀ k ok, s.grew = some (k,ok) →
      0 < k ∧ a.size + (k-1)*page < p+n ∧ p+n ≤ a.size + k*page) := by
  rw [choices room]
  by_cases fit : p+n ≤ a.size
  · simp [fit,commit,Allocation.pages,limit,show p+n ≤ a.pages*page from fit]
  · have need := Nat.lt_of_not_ge fit
    have good := roundup need
    have bound := pages_fit need room
    cases h : a.growOK
    · simp [fit,Allocation.pages,limit,good]
    · have full : p+n ≤ (a.pages + extra a.size (p+n)) * page := by
        rw [Nat.add_mul]
        exact good.2.2
      simp [fit,Allocation.pages,commit,bound,full,good]

theorem status_ok (room : p+n ≤ memoryLimit) :
    (allocate a p n).status = .written ↔
      (p+n ≤ a.size ∨ a.growOK = true) ∧ a.setOK = true ∧ a.copyOK = true := by
  rw [choices room]
  by_cases fit : p+n ≤ a.size <;> cases hg : a.growOK <;> cases hs : a.setOK <;>
    cases hw : a.copyOK <;> simp [commit,Allocation.status,fit,hs,hw]

theorem post (m : Memory) (xs : Bytes) (room : p+xs.length ≤ memoryLimit) :
    let s := allocate a p xs.length
    s.bump p xs.length = (if s.status = .unavailable then p else p+xs.length) ∧
    s.memory m p xs = (if s.status = .written then install m p xs else m) := by
  rw [choices room]
  by_cases fit : p+xs.length ≤ a.size <;> cases a.growOK <;> cases hs : a.setOK <;>
    cases hw : a.copyOK <;>
    simp [commit,Allocation.status,Allocation.bump,Allocation.memory,fit,hs,hw]

theorem retained (room : p+n ≤ memoryLimit) (need : a.size < p+n)
    (grow : a.growOK = true) (failed : a.setOK = false) :
    let s := allocate a p n
    a.pages < s.pages a ∧ s.bump p n = p ∧ s.wrote = none ∧ s.status = .unavailable := by
  rw [choices room]
  simp [commit,Nat.not_le.mpr need,grow,failed,Allocation.pages,Allocation.bump,
    Allocation.status,(roundup need).1]

end ReadRuntime
