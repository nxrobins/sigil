import SourceShim.Flow

namespace SourceShim
open Tag

def times := [frozen,wallGrant]
def draws := [state,secureGrant,yes,entry,low,high,allocate]
def outputSites := [exports,named,output]

/-- Independently specified chronology of source operations. Wrapper
    return follows all cleanup, even after an unsuccessful entropy call. -/
def sequence : Route → List Tag
  | .deniedTime => times ++ [no,entry,deny,exitSite,returned]
  | .fixedTime => times ++ [yes,entry,useFrozen,exitSite,returned]
  | .preEpoch => times ++ [yes,entry,sample,elapsed,defaultZero,exitSite,returned]
  | .elapsedTime => times ++ [yes,entry,sample,elapsed,millis,narrow,defaultZero,exitSite,returned]
  | .deniedDraw => [state,secureGrant,no,entry,deny,returned]
  | .fixedLow | .liveLow => [state,secureGrant,yes,entry,low,bad,returned]
  | .fixedHigh | .liveHigh => [state,secureGrant,yes,entry,low,high,bad,returned]
  | .failed => draws ++ [request,response,fail,release,returned]
  | .fixedMissing => draws ++ [expect,fill,exports,err500,release,returned]
  | .liveMissing => draws ++ [request,response,exports,err500,release,returned]
  | .fixedError => draws ++ [expect,fill] ++ outputSites ++ [err500,signed,release,returned]
  | .liveError => draws ++ [request,response] ++ outputSites ++ [err500,signed,release,returned]
  | .fixedDone => draws ++ [expect,fill] ++ outputSites ++ [packed,exitSite,signed,release,returned]
  | .liveDone => draws ++ [request,response] ++ outputSites ++ [packed,exitSite,signed,release,returned]

def tags (vs : List Visit) := (vs.map Visit.tag).filter (· != .pass)
def bound := 42
def visits (r : Route) := (walk graph r bound).getD []

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem executes (r : Route) : walk graph r bound = some (visits r) ∧
    tags (visits r) = sequence r := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem budget (r m) :
    walk graph r m = if (visits r).length ≤ m then some (visits r) else none :=
  SourceShim.exact (executes r).1 m

theorem sharp : (visits .fixedDone).length = bound ∧
    walk graph .fixedDone (bound-1) = none := ⟨rfl,rfl⟩

def routes : List Route :=
  [.deniedTime,.fixedTime,.preEpoch,.elapsedTime,.deniedDraw,.fixedLow,.liveLow,.fixedHigh,
   .liveHigh,.failed,.fixedMissing,.liveMissing,.fixedError,.liveError,.fixedDone,.liveDone]

theorem exhaustive (r : Route) : r ∈ routes := by cases r <;> decide

theorem terminal {r vs} (sub : vs <+: visits r) :
    Tag.returned ∈ tags vs ↔ vs = visits r := by
  constructor
  · intro mem
    apply Classical.byContradiction
    intro ne
    have short : vs.length ≤ (visits r).length - 1 := by
      have le := sub.length_le
      have neq : vs.length ≠ (visits r).length := ne ∘ sub.eq_of_length
      omega
    have before : vs <+: (visits r).dropLast := by
      rw [List.dropLast_eq_take]
      exact List.prefix_iff_eq_take.mpr (by rw [List.take_take,Nat.min_eq_left short]; exact List.prefix_iff_eq_take.mp sub)
    have absent : (tags (visits r).dropLast).contains .returned = false := by
      cases r <;> decide +kernel
    have contained : tags vs <+: tags (visits r).dropLast := (before.map _).filter _
    exact absurd (contained.subset mem) (by simpa using absent)
  · intro eq
    rw [eq,(executes r).2]
    cases r <;> decide

end SourceShim
