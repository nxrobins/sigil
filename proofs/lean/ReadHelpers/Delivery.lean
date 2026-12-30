import ReadHelpers.Capacity

namespace ReadHelpers.Output
open CsvRead ReadRuntime

def schedule (s : Allocation) (p n : Nat) : Effects :=
  ⟨s.grew,s.set.map (p+n,·),s.wrote.map (p,n,·)⟩

def terminal (s : Allocation) (p n : Nat) :=
  if s.status = .written then Value.packed (schedule s p n) (pack p n)
  else Value.reported (schedule s p n) 500

theorem finished (c : Config) (g) :
    (finish c g).state = terminal (commit c.arena g) c.bump c.length := by
  cases h : c.arena.setOK <;> cases w : c.arena.copyOK <;>
    simp [finish,h,w,terminal,schedule,Allocation.status,commit]

def defaultConfig (a : Arena) (p n : Nat) : Config := ⟨a,memoryLimit,p,n⟩

theorem projected (a p n) :
    (normal (defaultConfig a p n)).state = terminal (allocate a p n) p n := by
  simp only [normal,allocate,defaultConfig]
  split
  · rfl
  split
  · exact finished _ _
  split
  · rfl
  split
  · exact finished _ _
  · rfl

def log (p : Nat) (xs : Bytes) (e : Effects) : Journal :=
  (e.growth.toList.map fun (n,ok) => Action.grow n ok) ++
  (e.update.toList.map fun (k,ok) => Action.set k ok) ++
  (match e.update with | some (k,true) => [.model (.bump p k)] | _ => []) ++
  (e.transfer.toList.map fun (q,n,ok) => Action.copy q n ok) ++
  (match e.transfer with | some (q,_,true) => [.model (.write q xs)] | _ => [])

theorem changes (s : Allocation) (p xs) :
    log p xs (schedule s p xs.length) = s.changes p xs := by
  rcases s with ⟨g,u,w⟩
  cases u <;> cases w <;> simp [log,schedule,Allocation.changes]
  all_goals repeat' split
  all_goals simp_all

def reply (p : Nat) (xs : Bytes) : Value → Option (Response × Journal)
  | .packed e raw =>
    if raw = pack p xs.length then some (.data p xs,log p xs e) else none
  | .reported e 500 =>
    some (.error (if e.update == some (p+xs.length,true) then .copy else .reserve),log p xs e)
  | _ => none

theorem dispatch (s : Allocation) (p xs) :
    reply p xs (terminal s p xs.length) = some (s.response p xs,s.changes p xs) := by
  have eq := changes s p xs
  unfold terminal
  split <;> simp only [reply,eq,if_true]
  all_goals
    rcases s with ⟨g,u,w⟩
    cases u with
    | none => simp_all [Allocation.status,Allocation.response,schedule]
    | some b => cases b <;> simp_all [Allocation.status,Allocation.response,schedule]

def output (a p xs) :=
  (execute (defaultConfig a p (List.length xs))).bind fun o => reply p xs o.state

theorem refines {a p xs} (hp : p < word) (hn : List.length xs < word) :
    output a p xs =
      some ((allocate a p xs.length).response p xs,(allocate a p xs.length).changes p xs) := by
  unfold output
  have e := complete (c:=defaultConfig a p xs.length) hp hn
  rw [e,Option.bind_some,projected,dispatch]

end ReadHelpers.Output
