import WriteShim.Execution

namespace WriteShim
open FileWrite

def keep : Action → Option Entry
  | .model e => some e
  | _ => none

def diagnostic : Action → Option (Int × Nat)
  | .exit value n => some (value,n)
  | _ => none

def erase (log : List Action) := log.filterMap keep
def diagnostics (log : List Action) := log.filterMap diagnostic

def putIO (e : Event) := Action.model (.io e)

theorem io (es : List Event) :
    erase (es.map putIO) = es.map Entry.io ∧ diagnostics (es.map putIO) = [] := by
  induction es <;> simp_all [erase,diagnostics,putIO,keep,diagnostic]

theorem delivered (c : Call) (s : String) (o actual : Object) (xs : Bytes)
    (cap : xs.length ≤ bodyCap) :
    let a := serve actual xs c.turns
    let t := writeAll actual xs c.turns
    let r := finished s o actual xs t
    erase r.log = (FileWrite.checked s o true ++ [Mediation.openUnix o.path]).map Entry.mediate ++
      .truncate actual :: a.events.map Entry.io ∧
    r.outcome.code = a.status.code ∧
    diagnostics r.log = [(a.status.code,if a.status.code = 0 then xs.length else 0)] := by
  have limit : xs.length.toUInt32.toNat = xs.length := by
    rw [Nat.toUInt32_eq,UInt32.toNat_ofNat',Nat.mod_eq_of_lt]
    unfold bodyCap at cap
    omega
  rw [reassemble]
  generalize writeAll actual xs c.turns = t
  obtain ⟨k,es⟩ := t
  have ei := (io es).1
  have di := (io es).2
  unfold erase putIO at ei
  unfold diagnostics putIO at di
  cases k <;> simp [finished,cleanup,opening,checkedAt,looked,bodyInput,pathInput,entered,
    Transfer.finish,Outcome.code,Status.code,Fault.code,FileWrite.checked,erase,diagnostics,
    List.filterMap_append,ei,di,keep,diagnostic,limit]

def Relates (c : Call) (r : Result) :=
  let j := history c.request c.world c.turns
  erase r.log = j ∧ replies j = [r.outcome.code] ∧
  diagnostics r.log = exits c.request.guest.body.len.toInt.toNat j ∧
  r.log.head? = some (.model (.mediate .enter))

theorem resolved (c : Call) (s xs o)
    (dec : decode c.request.guest = .ok (s,xs)) (hit : c.resolve s = .found o) :
    Relates c (afterGrant c s xs o) := by
  obtain ⟨_,_,_,_,_,_,bytes⟩ := FileWrite.decoded.mp dec
  obtain ⟨_,_,len,cap,_⟩ := exact_copy bytes
  simp only [Relates,history,mediate,dec,Call.world,hit,afterGrant]
  cases c.request.allows o.path with
  | false => exact ⟨rfl,rfl,rfl,rfl⟩
  | true =>
    cases c.openAt o.path with
    | loop | other | absent => exact ⟨rfl,rfl,rfl,rfl⟩
    | opened a =>
      have h := delivered c s o a xs cap
      have out := reports (FileWrite.checked s o true ++ [Mediation.openUnix o.path])
        a xs c.turns xs.length
      rw [← len]
      refine ⟨h.1,?_,h.2.2.trans out.2.symm,rfl⟩
      exact out.1.trans (congrArg (fun n => [n]) h.2.1.symm)

theorem looked_up (c : Call) (s xs) (dec : decode c.request.guest = .ok (s,xs)) :
    Relates c (afterLookup c s xs) := by
  rw [afterLookup]
  cases h : c.resolve s with
  | found o => exact resolved c s xs o dec h
  | unresolved | noName =>
    simp only [Relates,history,mediate,dec,Call.world,h]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem refinement (c : Call) : Relates c (normal c) := by
  rw [normal]
  cases mem : c.request.guest.memory with
  | none =>
    simp only [Relates,history,mediate,decode,mem]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | some m =>
    cases bump : c.request.guest.bumpExport with
    | false =>
      simp only [Relates,history,mediate,decode,mem,bump]
      exact ⟨rfl,rfl,rfl,rfl⟩
    | true =>
      cases name : copy m pathCap c.request.guest.path with
      | error f =>
        simp only [Relates,history,mediate,decode,mem,bump,name,text]
        exact ⟨rfl,rfl,rfl,rfl⟩
      | ok raw =>
        simp only [text,name]
        cases h : String.fromUTF8? (ByteArray.mk raw.toArray) with
        | none =>
          simp only [Relates,history,mediate,decode,mem,bump,name,h]
          exact ⟨rfl,rfl,rfl,rfl⟩
        | some s =>
          simp only [afterText]
          cases body : copy m bodyCap c.request.guest.body with
          | error f =>
            simp only [Relates,history,mediate,decode,mem,bump,name,h,body]
            exact ⟨rfl,rfl,rfl,rfl⟩
          | ok xs => exact looked_up c s xs (FileWrite.decoded.mpr ⟨m,raw,mem,bump,name,h,body⟩)

end WriteShim
