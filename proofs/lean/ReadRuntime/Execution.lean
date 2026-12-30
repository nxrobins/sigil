import ReadRuntime.Paths

namespace ReadRuntime
open CsvRead

variable {h : Host} {r : Request} {m : Memory}

/-- Unroll the actual successor chain to the first dynamic branch on
    the Result of std::fs::read. The first 13 blocks have retired. -/
def afterRead (h : Host) (r : Request) (s : String) (o : Object) (t : Transfer) :=
  walk code h r (.ok s) 11 51 (.read t) (obtained r s o t)
    [0,1,2,4,6,7,8,9,11,12,13,14,22]

theorem read_path (h r s o t) : afterRead h r s o t = some (transferRun h r s o t) := by
  cases t with
  | unopened | interrupted => rfl
  | complete a xs =>
    change walk code h r (.ok s) 5 (if xs.length > fileLimit then 58 else 59) (.bytes xs)
      (obtained r s o (.complete a xs) ++ [.measure xs.length])
      [0,1,2,4,6,7,8,9,11,12,13,14,22,51,52,53,54,56,57] = _
    simp only [transferRun]
    split
    · rfl
    · simp only [walk,code,step,List.append_nil]
      rfl

def decision (h : Host) (r : Request) (s : String) (o : Object) (ok : Bool) :=
  walk code h r (.ok s) 13 (if ok then 14 else 15) (.decision o ok)
    (checked r s o ok) [0,1,2,4,6,7,8,9,11,12,13]

theorem decide_path (h r s o) : decision h r s o (r.allows o.path) = some (admitted h r s o) := by
  unfold admitted
  cases eq : r.allows o.path
  · rfl
  · exact read_path h r s o (h.fetch o.path)

theorem lookup_path (h r s) :
    walk code h r (.ok s) 24 0 .start [.exports] [] = some (summary h r (.ok s)) := by
  change walk code h r (.ok s) 20 6 (.resolved (h.lookup s))
    (resolved r s (h.lookup s)) [0,1,2,4] = _
  simp only [summary]
  cases eq : h.lookup s
  · rfl
  · rename_i obj
    exact decide_path h r s obj

theorem executes (placed : Placed h.arena r m) : machine h r m = some (path h r) := by
  rw [machine,decode placed,path]
  cases textOf r with
  | error => rfl
  | ok s => exact lookup_path h r s

theorem route (h r) : ∃ q ∈ routes, (path h r).visited = q.blocks := by
  unfold path summary
  split
  · exact ⟨.argument,(enumerated _).1,rfl⟩
  · split
    · exact ⟨.lookup,(enumerated _).1,rfl⟩
    · unfold admitted
      split
      · unfold transferRun
        dsimp only
        split
        · split
          · exact ⟨.large,(enumerated _).1,rfl⟩
          · exact ⟨.output,(enumerated _).1,rfl⟩
        · exact ⟨.failed,(enumerated _).1,rfl⟩
      · exact ⟨.denied,(enumerated _).1,rfl⟩

end ReadRuntime
