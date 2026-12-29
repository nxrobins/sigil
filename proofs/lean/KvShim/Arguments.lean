import KvShim.Events

namespace KvShim
open KeyValue
open KvIdentity (kind)

/-- Keep the stage of an argument error even when several stages
    return the same ABI code. -/
inductive Parsed where
  | stop (r : Route) (f : Fault)
  | ok (i : Intent)

def parse (c : Call) : Option Parsed := do
  let k := kind c.method
  if !c.input.exports then return .stop (.missingExports k) .exports
  let name ← WriteShim.bytes c.input.memory 256 c.ns
  match WriteShim.text name with
  | .error f => return .stop (.badName k) f
  | .ok s =>
    match ← WriteShim.bytes c.input.memory 1024 c.key with
    | .error f => return .stop (.badKey k) f
    | .ok key =>
      match c.method with
      | .get => return .ok ⟨s,key,.get⟩
      | .delete => return .ok ⟨s,key,.delete⟩
      | .put arg =>
        match ← WriteShim.bytes c.input.memory 5242880 arg with
        | .error f => return .stop .badValue f
        | .ok bs => return .ok ⟨s,key,.put bs⟩

def reject (r : Route) (f : Fault) : Facts := {route := r, fault := f}

def Correct (c : Call) : Parsed → Prop
  | .ok i => decode c = .ok i
  | .stop r f => decode c = .error f ∧ r.method = kind c.method ∧
      summary (reject r f) = some ⟨[.enter,.reply f.code none],f.code⟩

theorem parsed (c : Call) : ∃ a, parse c = some a ∧ Correct c a := by
  obtain ⟨m,ns,key,op⟩ := c
  simp only [parse,WriteShim.bytes_eq,Option.bind_eq_bind,Option.bind_some]
  cases ex : m.exports with
  | false =>
    refine ⟨.stop (.missingExports (kind op)) .exports,rfl,?_⟩
    simp only [Correct,decode,ex,Bool.false_eq_true,↓reduceIte]
    cases op <;> exact ⟨trivial,rfl,rfl⟩
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    cases hn : FileWrite.copy m.memory 256 ns with
    | error f =>
      refine ⟨.stop (.badName (kind op)) f,rfl,?_⟩
      simp only [Correct,decode,ex,if_true,namespaceCap,hn]
      cases op <;> exact ⟨trivial,rfl,rfl⟩
    | ok raw =>
      simp only [WriteShim.text]
      cases text : String.fromUTF8? (ByteArray.mk raw.toArray) with
      | none =>
        refine ⟨.stop (.badName (kind op)) .utf8,rfl,?_⟩
        simp only [Correct,decode,ex,if_true,namespaceCap,hn,text]
        cases op <;> exact ⟨trivial,rfl,rfl⟩
      | some name =>
        simp only
        cases hk : FileWrite.copy m.memory 1024 key with
        | error f =>
          refine ⟨.stop (.badKey (kind op)) f,rfl,?_⟩
          simp only [Correct,decode,ex,if_true,namespaceCap,hn,text,keyCap,hk]
          cases op <;> exact ⟨trivial,rfl,rfl⟩
        | ok bs =>
          cases op with
          | get =>
            refine ⟨.ok ⟨name,bs,.get⟩,rfl,?_⟩
            simp [Correct,decode,ex,namespaceCap,hn,text,keyCap,hk,payload]
          | delete =>
            refine ⟨.ok ⟨name,bs,.delete⟩,rfl,?_⟩
            simp [Correct,decode,ex,namespaceCap,hn,text,keyCap,hk,payload]
          | put arg =>
            simp only
            cases hv : FileWrite.copy m.memory 5242880 arg with
            | error f =>
              refine ⟨.stop .badValue f,rfl,?_⟩
              simp only [Correct,decode,ex,namespaceCap,hn,text,keyCap,hk,payload,if_true,
                valueCap,FileWrite.bodyCap,hv]
              exact ⟨trivial,rfl,rfl⟩
            | ok xs =>
              refine ⟨.ok ⟨name,bs,.put xs⟩,rfl,?_⟩
              simp [Correct,decode,ex,namespaceCap,hn,text,keyCap,hk,payload,
                valueCap,FileWrite.bodyCap,hv]

end KvShim
