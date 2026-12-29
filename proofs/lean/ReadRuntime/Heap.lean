import ReadRuntime.Hook
namespace ReadRuntime
open CsvRead

structure Heap where
  pages : Nat
  bump : Nat
  memory : Memory

def Heap.update (x : Heap) : Action → Heap
  | .grow k true => {x with pages := x.pages + k}
  | .set p true => {x with bump := p}
  | .model (.write p xs) => {x with memory := install x.memory p xs}
  | _ => x

def Heap.apply (x : Heap) (j : Journal) := j.foldl Heap.update x
def initial (h : Host) (r : Request) (m : Memory) : Heap := ⟨h.arena.pages,r.bump,m⟩

theorem append (x : Heap) (j k) : x.apply (j ++ k) = (x.apply j).apply k :=
  List.foldl_append

theorem unchanged (x : Heap) {e} (harmless : ReadRuntime.harmless e = true) :
    x.update e = x := by
  cases e <;> try rfl
  · rename_i ev
    cases ev <;> first | rfl | contradiction
  all_goals contradiction

theorem before_read (x : Heap) (j : Journal) (safe : ∀ e ∈ j, harmless e = true) :
    x.apply j = x := by
  induction j generalizing x with
  | nil => rfl
  | cons e j ih =>
    change (x.update e).apply j = x
    rw [unchanged x (safe e (by simp))]
    exact ih _ fun e h => safe e (by simp [h])

variable {h : Host} {r : Request} {s : String} {o : Object} {m : Memory}

theorem effect (h r m xs) (room : r.bump + List.length xs ≤ memoryLimit) :
    let a := allocate h.arena r.bump xs.length
    (initial h r m).apply (a.changes r.bump xs) =
      ⟨a.pages h.arena,a.bump r.bump xs.length,a.memory m r.bump xs⟩ := by
  rw [choices room]
  by_cases fit : r.bump + xs.length ≤ h.arena.size <;> cases h.arena.growOK <;>
    cases hs : h.arena.setOK <;> cases hw : h.arena.copyOK <;>
    simp [commit,fit,hs,hw,initial,Allocation.changes,Allocation.pages,Allocation.bump,
      Allocation.memory,Heap.apply,Heap.update]

theorem writeback (m : Memory) {a xs} (ok : Allowed r (h.world r) s o)
    (tx : h.fetch o.path = .complete a xs) (limit : xs.length ≤ fileLimit) :
    let result := (initial h r m).apply (path h r).exit.journal
    let alloc := allocate h.arena r.bump xs.length
    result = ⟨alloc.pages h.arena,alloc.bump r.bump xs.length,alloc.memory m r.bump xs⟩ := by
  rw [authorized ok,tx]
  simp only [transferRun,if_neg (Nat.not_lt.mpr limit),emit,append]
  exact effect h r m xs (space ok.bounded limit)

theorem stored (m : Memory) {a xs} (ok : Allowed r (h.world r) s o)
    (tx : h.fetch o.path = .complete a xs) (limit : xs.length ≤ fileLimit) :
    ((initial h r m).apply (path h r).exit.journal).memory =
       store m (path h r).exit.result := by
  rw [writeback m ok tx limit,authorized ok,tx]
  simp only [transferRun,if_neg (Nat.not_lt.mpr limit),emit]
  have room := space ok.bounded limit
  rw [choices room]
  by_cases fit : r.bump + xs.length ≤ h.arena.size <;> cases h.arena.growOK <;>
    cases hs : h.arena.setOK <;> cases hw : h.arena.copyOK <;>
    simp [commit,fit,hs,hw,Allocation.memory,Allocation.response,store]

theorem memory (h r m) :
    ((initial h r m).apply (path h r).exit.journal).memory =
      store m (path h r).exit.result := by
  unfold path textOf
  split
  · rfl
  next size =>
    cases txt : r.text with
    | none => rfl
    | some s =>
      simp only [summary]
      cases found : h.lookup s with
      | none => rfl
      | some obj =>
        simp only [admitted]
        cases grant : r.allows obj.path with
        | false => rfl
        | true =>
          simp only [if_true]
          have ok : Allowed r (h.world r) s obj :=
            ⟨Nat.le_of_not_lt size,txt,found,(allows_iff ..).mp grant⟩
          cases tx : h.fetch obj.path with
          | unopened | interrupted => rfl
          | complete a xs =>
            by_cases big : fileLimit < xs.length
            · simp only [transferRun,if_pos big]; rfl
            · have result := stored m ok tx (Nat.le_of_not_lt big)
              rw [authorized ok,tx] at result
              exact result

end ReadRuntime
