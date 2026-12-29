import SourceShim.Binding

namespace SourceShim
open HostSources

abbrev Access := String × UInt8

def clockAccess : List Access :=
  [("clock-grants",0),("instrumentation",1),("wall",0)]

def randomAccess : List Access :=
  [("entropy",2),("guest",2),("instrumentation",1),("random-grants",0),("seed-state",2)]

def access (clock : Bool) := if clock then clockAccess else randomAccess

/-- A conservative read/write envelope at each site. Events include
    possible subscriber writes even when a filter is disabled. -/
def uses : Tag → List Access
  | .frozen | .wallGrant => [("clock-grants",0)]
  | .state | .expect | .fill => [("seed-state",2)]
  | .secureGrant => [("random-grants",0)]
  | .sample => [("wall",0)]
  | .request => [("entropy",2)]
  | .exports | .output => [("guest",2)]
  | .entry | .exitSite => [("instrumentation",1)]
  | _ => []

theorem profile :
    descriptor =
    "SIGIL-HOST-PROFILE".toUTF8.data.toList ++ [0,1,0,0,0] ++
    FileWrite.field "research-sources" ++ [1,0,0,0,0,0,0,0,7,0,0,0] ++
    domains.flatMap (fun (s,k) => FileWrite.field s ++ [k,0,1]) ++ [2,0,0,0] ++
    opDecl "random_bytes" 1 randomAccess ++ opDecl "time_now" 0 clockAccess := rfl

def compliant (r : Route) :=
  ((sequence r).flatMap uses).all ((access r.clock).contains ·)

theorem footprint {r vs} (p : vs <+: visits r) :
    ∀ u ∈ (tags vs).flatMap uses, u ∈ access r.clock := by
  have h : compliant r = true := by cases r <;> decide +kernel
  have all := List.all_eq_true.mp h
  rw [←(executes r).2] at all
  exact fun _ mem => List.mem_of_elem_eq_true (all _ ((recorded p uses).subset mem))

theorem denialSites :
    (sequence .deniedTime).flatMap uses =
      [("clock-grants",0),("clock-grants",0),("instrumentation",1),("instrumentation",1)] ∧
    (sequence .deniedDraw).flatMap uses =
      [("seed-state",2),("random-grants",0),("instrumentation",1)] := ⟨rfl,rfl⟩

end SourceShim
