import SourceShim.Graph

namespace SourceShim

/-- Observable branch distinctions. In particular the preference test
    precedes length validation even when the length will be refused. -/
inductive Route where
  | deniedTime | fixedTime | preEpoch | elapsedTime | deniedDraw | fixedLow | liveLow | fixedHigh | liveHigh
  | failed | fixedMissing | liveMissing | fixedError | liveError | fixedDone | liveDone
  deriving Repr, DecidableEq

def Route.clock : Route → Bool
  | .deniedTime | .fixedTime | .preEpoch | .elapsedTime => true
  | _ => false

def test (r : Route) : Test → Bool
  | .preferred => [.fixedTime,.fixedLow,.fixedHigh,.fixedMissing,.fixedError,.fixedDone].contains r
  | .allowed => r != .deniedTime && r != .deniedDraw
  | .duration => r == .elapsedTime
  | .low => r == .fixedLow || r == .liveLow
  | .high => r == .fixedHigh || r == .liveHigh
  | .failed => r == .failed
  | .exports => r == .fixedMissing || r == .liveMissing
  | .outputErr => r == .fixedError || r == .liveError
  | .named => true

abbrev PC := Nat × Nat

structure Cursor where
  pc : PC
  stack : List PC := []

structure Visit where
  pc : PC
  tag : Tag
  deriving Repr, DecidableEq

inductive Step where
  | stop (v : Visit)
  | more (v : Visit) (next : Cursor)
  | invalid

def step (g : Graph) (r : Route) (c : Cursor) : Step := Id.run do
  let (f,n) := c.pc
  let some (tag,edge) := g[f]?.bind (·[n]?) | return .invalid
  let here : Visit := ⟨c.pc,tag⟩
  let jump := fun pc => Step.more here ⟨(f,pc),c.stack⟩
  let call := fun k resumeAt => Step.more here ⟨(k,0),(f,resumeAt)::c.stack⟩
  return match edge with
    | .next pc => jump pc
    | .branch t a b => jump (if test r t then b else a)
    | .call k pc => call k pc
    | .whenTrue t k pc => if test r t then call k pc else jump pc
    | .ret => match c.stack with
      | [] => .stop here
      | pc::rest => .more here ⟨pc,rest⟩
    | .impossible => .invalid

def drive (g : Graph) (r : Route) : Nat → Cursor → Option (List Visit)
  | 0,_ => none
  | n+1,c => match step g r c with
    | .invalid => none
    | .stop v => some [v]
    | .more v next => (drive g r n next).map (v :: ·)

def walk (g : Graph) (r : Route) (fuel : Nat) :=
  drive g r fuel {pc := (if r.clock then 0 else 2,0)}

theorem exact {g r n c xs} (ok : drive g r n c = some xs) (m) :
    drive g r m c = if xs.length ≤ m then some xs else none := by
  induction n generalizing c xs m with
  | zero => simp [drive] at ok
  | succ n ih =>
    rw [drive] at ok
    cases h : step g r c <;> rw [h] at ok
    · cases ok; cases m <;> simp [drive,h]
    · rename_i v next
      cases call : drive g r n next <;> simp only [call] at ok
      · cases ok
      cases ok
      cases m with
      | zero => simp [drive]
      | succ fuel => simp only [drive,h,ih call fuel,List.length_cons,Nat.succ_le_succ_iff]
                     split <;> rfl
    · cases ok

end SourceShim
