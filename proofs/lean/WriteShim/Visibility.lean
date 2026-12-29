import WriteShim.Contract

namespace WriteShim
open FileWrite hiding Decision
open ReadDisclosure (Decision)

/-- Distinct review questions, all pending. The comparison is internal.
    Neither its verdict nor a caller's policy is an execution permit. -/
structure Policy where
  resolution : Decision := .pending
  errors : Decision := .pending
  length : Decision := .pending
  partialWrites : Decision := .pending
  tracing : Decision := .pending

def permits (p : Policy) (x : Hooks) :=
  p.resolution == .allow && p.errors == .allow && p.length == .allow &&
    p.partialWrites == .allow && (!x.compiled || p.tracing == .allow)

structure View where
  code : Int
  records : List Signal
  deriving Repr, DecidableEq

def view (x : Hooks) (r : Result) : View := ⟨r.outcome.code,listen x r.log⟩

def compareWrite (b : Package) (p : Policy) (x : Hooks) (i : Session) : Option View := do
  guard (permits p x)
  let out ← run b i
  let .result r := out.state.reg | none
  return ⟨r.code,listen x out.state.log⟩

theorem comparison {b p x i v} : compareWrite b p x i = some v ↔
    permits p x = true ∧ b = canonical ∧ i.body.length ≤ bodyCap ∧
    ∃ z, i.route = some z ∧ v = view x (normal (i.call z)) := by
  constructor
  · intro yes
    simp only [compareWrite,Option.bind_eq_bind,Option.bind_eq_some_iff,WriteIdentity.permit] at yes
    obtain ⟨_,ok,out,pass,same⟩ := yes
    obtain ⟨pkg,cap,z,obs,rfl⟩ := admitted.mp pass
    cases same
    exact ⟨ok,pkg,cap,z,obs,rfl⟩
  · rintro ⟨ok,rfl,cap,z,obs,rfl⟩
    have runEq := admitted.mpr ⟨rfl,cap,z,obs,rfl⟩
    simp [compareWrite,guard,ok,runEq,Result.done,view]

theorem pending (b x i) : compareWrite b {} x i = none := by rfl

theorem refused {b p x i} (bad : b ≠ canonical ∨ permits p x ≠ true ∨ i.route = none) :
    compareWrite b p x i = none := by
  cases h : compareWrite b p x i with
  | none => rfl
  | some v =>
    obtain ⟨policy,pkg,_,_,obs,_⟩ := comparison.mp h
    rcases bad with wrong | permission | no
    · contradiction
    · contradiction
    · rw [no] at obs; contradiction

theorem same_status (o a b ts) (size : List.length a = List.length b) :
    (writeAll o a ts).status = (writeAll o b ts).status := by
  induction ts generalizing a b with
  | nil =>
    rw [writeAll,writeAll]
    split <;> split <;> rfl
  | cons t ts ih =>
    rw [writeAll.eq_def,writeAll.eq_def]
    dsimp only
    have both : a = [] ↔ b = [] := by rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,size]
    simp only [both]
    split
    · rfl
    cases t with
    | interrupted => exact ih _ _ size
    | quota n =>
      apply ih
      simp [size]
    | failed | zero => rfl

/-- The full internal journal contains the committed bytes. The view
    deliberately exposes just the signed result and typed signals. -/
theorem hide_payload {c c' : Call} {s xs ys}
    (left : decode c.request.guest = .ok (s,xs))
    (right : decode c'.request.guest = .ok (s,ys))
    (size : xs.length = ys.length)
    (resolve : c.resolve s = c'.resolve s)
    (roots : c.request.writeRoots = c'.request.writeRoots)
    (provider : c.openAt = c'.openAt) (schedule : c.turns = c'.turns) (x : Hooks) :
    view x (normal c) = view x (normal c') := by
  have result {k : Call} {bytes} (good : decode k.request.guest = .ok (s,bytes)) :
      (normal k).outcome.code =
        match k.resolve s with
        | .unresolved => -404
        | .noName => -400
        | .found o =>
          if k.request.allows o.path then
            match k.openAt o.path with
            | .loop => -403
            | .other | .absent => -500
            | .opened a => (writeAll a bytes k.turns).status.code
          else -403 := by
    obtain ⟨m,raw,mem,bump,path,name,body⟩ := FileWrite.decoded.mp good
    simp only [normal,mem,bump,path,text,name,afterText,body,afterLookup]
    cases k.resolve s with
    | unresolved | noName => rfl
    | found o =>
      simp only [afterGrant]
      split
      · cases k.openAt o.path <;> rfl
      · rfl
  simp only [view,trace (refinement c),trace (refinement c'),result left,result right]
  obtain ⟨_,_,_,_,_,_,lc⟩ := FileWrite.decoded.mp left
  obtain ⟨_,_,_,_,_,_,rc⟩ := FileWrite.decoded.mp right
  have ll := (exact_copy lc).2.2.1
  have rl := (exact_copy rc).2.2.1
  simp only [history,mediate,left,right,Call.world,Request.allows,resolve,roots,provider,schedule,
    ← ll,← rl,size]
  cases c'.resolve s with
  | unresolved | noName => rfl
  | found o =>
    dsimp only
    split
    · cases c'.openAt o.path with
      | loop | other | absent => rfl
      | opened a =>
        have traceEq (zs : Bytes) (ms) :=
          (reports ms a zs c'.turns ys.length).2
        simp only [Attempt.view,tail]
        rw [traceEq xs,traceEq ys]
        simp only [reassemble,Transfer.finish,same_status a _ _ _ size]
    · rfl

end WriteShim
