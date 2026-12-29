import WriteShim.Routes

namespace WriteShim
open FileWrite
open ReadHelpers (drive Trace tick advance)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def pathStack : Trace := [(2,1),(1,6),(0,2)]
def unixStack : Trace := (3,33)::pathStack

/-- The block immediately after OpenOptions::open in the MIR. -/
def atOpen (c : Call) (s : String) (o : Object) (xs : Bytes) (a : Attempt) :=
  drive graph (step c) 24 (4,6) unixStack
    (opened ⟨.target o xs,opening s o⟩ xs a)
    (toOpen.take 38).reverse

def atWrite (c : Call) (s : String) (o actual : Object) (xs : Bytes) (t : Transfer) :=
  drive graph (step c) 20 (4,12) unixStack
    (transfer ⟨.opened actual xs,opening s o ++ [.model (.truncate actual)]⟩ actual xs.length t)
    ((4,10)::toOpen.reverse)

theorem wrote (c s o a xs t) : atWrite c s o a xs t = some (finished s o a xs t).done := by
  obtain ⟨status,events⟩ := t
  cases status <;> rfl

theorem ranOpen (c s o xs) : atOpen c s o xs (c.openAt o.path) =
    some (match c.openAt o.path with
      | .loop => rejected .openError (opening s o) .noFollow
      | .absent | .other => rejected .openError (opening s o) .openIO
      | .opened id => finished s o id xs (writeAll id xs c.turns)).done := by
  cases c.openAt o.path with
  | loop | other | absent => rfl
  | opened id => exact wrote c s o id xs _

def atGrant (c : Call) (s : String) (xs : Bytes) (o : Object) (ok : Bool) :=
  let a : Frame := ⟨.target o xs,checkedAt s o ok⟩
  drive graph (step c) 34 (3,26) pathStack
    (if ok then a else a.atReg (.result (.rejected .denied)))
    (toGrant.take 28).reverse

theorem checked (c s xs o) :
    atGrant c s xs o (ReadProvider.first o.path c.request.writeRoots).isSome =
      some (afterGrant c s xs o).done := by
  have same : (ReadProvider.first o.path c.request.writeRoots).isSome =
      c.request.allows o.path := ReadProvider.grants ⟨[],c.request.writeRoots,false⟩ o.path
  rw [same,afterGrant]
  cases c.request.allows o.path with
  | false => rfl
  | true => exact ranOpen ..

def atLookup (c : Call) (s : String) (xs : Bytes) (l : Lookup) :=
  drive graph (step c) 46 (3,12) pathStack
    ⟨.lookup l xs,bodyInput ++ [.model (.mediate (.parent s))]⟩ (toParent.take 16).reverse

theorem lookedUp (c s xs) : atLookup c s xs (c.resolve s) = some (afterLookup c s xs).done := by
  rw [afterLookup]
  cases c.resolve s with
  | unresolved | noName => rfl
  | found o => exact checked ..

def atBody (c : Call) (m : Bytes) (s : String) :=
  drive graph (step c) 52 (3,4) pathStack ⟨.name m s,pathInput⟩ toBody.reverse

theorem decodedBody (c m s) : atBody c m s = some (afterText c m s).done := by
  have helper : tick graph (step c) (3,4) pathStack ⟨.name m s,pathInput⟩ =
      .more (3,6) pathStack ⟨putBody s (copy m bodyCap c.request.guest.body),bodyInput⟩ := by
    have h : step c (.body bodyCap) ⟨.name m s,pathInput⟩ =
        some (false,⟨putBody s (copy m bodyCap c.request.guest.body),bodyInput⟩) := by
      simp only [step,bytes_eq,Option.bind_eq_bind,Option.bind_some]
      rfl
    rw [tick,show (graph[3]?.bind (·[4]?)) = some (.body bodyCap,.next 6) from rfl]
    simp only [h]
    rfl
  rw [atBody,drive,helper,afterText]
  cases copy m bodyCap c.request.guest.body with
  | error f => rfl
  | ok xs => exact lookedUp ..

def atPath (c : Call) (m : Bytes) :=
  drive graph (step c) 55 (3,0) pathStack
    ⟨.memory m,entered ++ [.inside .arguments]⟩ toPath.reverse

theorem decodedPath (c m) : atPath c m =
    some (match text (copy m pathCap c.request.guest.path) with
      | .error f => early .path pathInput f
      | .ok name => afterText c m name).done := by
  let input : Frame := ⟨.memory m,entered ++ [.inside .arguments]⟩
  have helper : tick graph (step c) (3,0) pathStack input =
      .more (3,1) pathStack ⟨putName m (text (copy m pathCap c.request.guest.path)),pathInput⟩ := by
    have h : step c (.path pathCap) input =
        some (false,⟨putName m (text (copy m pathCap c.request.guest.path)),pathInput⟩) := by
      simp only [step,input,string_eq,Option.bind_eq_bind,Option.bind_some]
      rfl
    rw [tick,show (graph[3]?.bind (·[0]?)) = some (.path pathCap,.next 1) from rfl]
    simp only [h]
    rfl
  rw [atPath,drive,helper]
  cases text (copy m pathCap c.request.guest.path) with
  | error f => rfl
  | ok name => exact decodedBody ..

theorem executes (c : Call) : execute c = some (normal c).done := by
  change drive graph (step c) 59 (1,1) [(0,2)]
    ⟨exports c.request.guest,entered⟩ [(1,0),(0,1),(0,0)] = _
  rw [exports,normal]
  cases c.request.guest.memory with
  | none => rfl
  | some m =>
    cases c.request.guest.bumpExport with
    | false => rfl
    | true => exact decodedPath ..

theorem threshold (c : Call) (k : Nat) :
    execute c k = if (normal c).route.blocks.length ≤ k then some (normal c).done else none :=
  ReadHelpers.exact_steps (executes c) k

end WriteShim
