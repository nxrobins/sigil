import Functional.Wasm.Engine

namespace Functional.Wasm

/-- Only immutable code is reusable. Even the body in a proposed cache hit
    is untrusted. There is no cached instance, grant snapshot or fuel. -/
structure Cached where
  image : Bytes
  fn : Body

/-- The selected module and actual normalization result come from the
    invoker. The host requirement is encoded as the whole profile section.
    A code cache miss is represented by none. A stale hit must fail. -/
structure Request where
  supplied : Bytes
  normalized : Bytes
  host : Bytes
  exportName : String
  functionIndex : Nat
  outerRing : Bool
  grantCount : Nat
  hit : Option Cached

def freshRequest (image : Bytes) : Request :=
  ⟨image,image,profile,"tool__tool_main",8,false,0,none⟩

def pin (req : Request) (inner : ByteArray) : Bool :=
  req.supplied == inner.data.toList && req.normalized == req.supplied &&
  req.host == profile && req.exportName == "tool__tool_main" &&
  req.functionIndex == 8 && !req.outerRing && req.grantCount == 0

def select (req : Request) (inner : ByteArray) : Option Body := do
  guard (pin req inner)
  let fn ← parse req.normalized
  match req.hit with
  | none => return fn
  | some c =>
    guard (c.image == req.normalized && decide (c.fn = fn))
    return c.fn

theorem selected {req : Request} {inner : ByteArray} {fn : Body}
    (h : select req inner = some fn) :
    req.supplied = inner.data.toList ∧ req.normalized = inner.data.toList ∧
    req.host = profile ∧ req.exportName = "tool__tool_main" ∧ req.functionIndex = 8 ∧
    req.outerRing = false ∧ req.grantCount = 0 ∧
    parse inner.data.toList = some fn ∧
    ∀ c, req.hit = some c → c.image = inner.data.toList ∧ c.fn = fn := by
  have hp : pin req inner = true := by
    cases he : pin req inner with
    | true => rfl
    | false => simp [select,he,guard] at h; cases h
  have hp' := hp
  simp only [pin,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hs,hn⟩,hh⟩,he⟩,hi⟩,hr⟩,hg⟩ := hp'
  have eq := hn.trans hs
  refine ⟨hs,eq,hh,he,hi,hr,hg,?_⟩
  cases hd : parse inner.data.toList with
  | none => simp [select,hp,eq,hd,guard] at h
  | some b =>
    cases hc : req.hit with
    | none => simp [select,hp,eq,hd,guard,hc] at h; simp [h]
    | some c =>
      by_cases ha : c.image = inner.data.toList ∧ c.fn = b
      · simp [select,hp,eq,hd,guard,hc,ha.1,ha.2] at h
        simp [ha.1,ha.2,h]
      · simp [select,hp,eq,hd,guard,hc,ha] at h
        cases h

theorem selects_fresh {inner : ByteArray} {fn : Body} (hp : parse inner.data.toList = some fn) :
    select (freshRequest inner.data.toList) inner = some fn ∧
    select {freshRequest inner.data.toList with hit := some ⟨inner.data.toList,fn⟩} inner =
      some fn := by
  simp [select, freshRequest, pin, hp, guard]

/-- The active segment is the only table initialization. The function
    has no global or table operators. The host advances the bump pointer
    exactly once and copies the Public bytes into fresh zeroed memory. -/
structure Instance where
  table : List Nat
  bump : Nat
  memory : Nat → Option UInt8
  state : Config

def instantiate (fn : Body) (xs : Array UInt8) (budget : Nat) : Option Instance := do
  guard (xs.size ≤ 4096 ∧ budget < 2^64)
  let ptr := 1024
  guard (ptr + xs.size ≤ 65536)
  let memory := fun a =>
    if a < 65536 then
      if ptr ≤ a ∧ a < ptr + xs.size then xs[a-ptr]? else some 0
    else none
  let args := [Value.i64 (BitVec.ofNat 64 ptr), .i64 (BitVec.ofNat 64 xs.size)]
  let st := Config.mk (.live fn.code [] (args ++ fn.locals.map zero) []) budget []
  return ⟨[8],ptr+xs.size,memory,st⟩

theorem initialized (fn : Body) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget : Nat) (hb : budget < 2^64) :
    instantiate fn xs budget = some ⟨[8],base+xs.size,page xs,start fn xs budget⟩ := by
  simp [instantiate, guard, hx, hb, show 1024 + xs.size ≤ 65536 by omega]
  refine ⟨rfl, ?_, rfl⟩
  apply funext
  intro a
  unfold page base
  repeat' split
  all_goals try omega
  all_goals first
    | rfl
    | simp [show a-1024 < xs.size by omega]
    | simp [Array.getElem?_eq_none (show xs.size ≤ a-1024 by omega)]

/-- Invoke only the newly initialized entry. A failure at any boundary
    returns no model result. This is an executable specification, and does
    not provide security admission, a certificate or a production API. -/
def invoke (s : Subject) (a0 a1 a2 selection inner outer : ByteArray) (req : Request)
    (xs : Array UInt8) (budget : Nat) : Option (Config × Meter) := do
  guard (check s a0 a1 a2 selection inner outer)
  let fn ← select req inner
  let inst ← instantiate fn xs budget
  engine xs (nWasm xs) inst.state ⟨0,1,0⟩

theorem invoked {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    {req : Request} {xs : Array UInt8} {budget : Nat} {w : Config} {m : Meter}
    (h : invoke s a0 a1 a2 selection inner outer req xs budget = some (w,m)) :
    check s a0 a1 a2 selection inner outer = true ∧
    select req inner = some (body s) ∧ xs.size ≤ 4096 ∧ budget < 2^64 ∧
    instantiate (body s) xs budget =
      some ⟨[8],base+xs.size,page xs,start (body s) xs budget⟩ ∧
    fulfilled s xs budget w ∧ w = expected s xs budget ∧ m.total ≤ 196657 ∧
    observe (air s xs budget (nAir xs)) = some w := by
  have hc : check s a0 a1 a2 selection inner outer = true := by
    cases he : check s a0 a1 a2 selection inner outer with
    | false => simp [invoke,he,guard] at h; cases h
    | true => rfl
  cases hs : select req inner with
  | none => simp [invoke,hc,hs,guard] at h
  | some fn =>
    have hr := (selected hs).2.2.2.2.2.2.2.1
    have hp := (checked hc).2.2.2.1
    have he : fn = body s := Option.some.inj ((parse_exact hr).1.symm.trans hp)
    subst fn
    have bounds : xs.size ≤ 4096 ∧ budget < 2^64 := by
      apply Classical.byContradiction
      intro hb
      simp [invoke,hc,hs,instantiate,guard,hb] at h
      cases h
    have hi := initialized (body s) xs bounds.1 budget bounds.2
    obtain ⟨b,t,u,hd,hl,ht,hf,hw⟩ := validated_launch hc xs bounds.1 budget
    rw [hp] at hd
    cases hd
    have eq : launch xs (body s) budget (nWasm xs) = some (w,m) := by
      simpa [invoke, guard,hc,hs,hi,launch,limit] using h
    have same := Option.some.inj (hl.symm.trans eq)
    cases same
    exact ⟨hc,rfl,bounds.1,bounds.2,hi,hf,hw,ht,
      (air_result s xs bounds.1 budget _ (Nat.le_refl _)).trans (congrArg some hw.symm)⟩

theorem invocation_exists {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (hc : check s a0 a1 a2 selection inner outer = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget : Nat) (hb : budget < 2^64) :
    let req := freshRequest inner.data.toList
    let warm := {req with hit := some ⟨inner.data.toList,body s⟩}
    let run := invoke s a0 a1 a2 selection inner outer
    ∃ m, run req xs budget = some (expected s xs budget,m) ∧
      run warm xs budget = some (expected s xs budget,m) := by
  obtain ⟨fn,w,m,hd,hl,_,_,hw⟩ := validated_launch hc xs hx budget
  obtain ⟨_,_,_,hp,he,_⟩ := checked hc
  rw [hp] at hd
  cases hd
  have dec : parse inner.data.toList = some (body s) := by
    simp [parse,hp,he,guard]
  obtain ⟨cold,warm⟩ := selects_fresh dec
  rw [hw] at hl
  have hi := initialized (body s) xs hx budget hb
  refine ⟨m,?_,?_⟩ <;>
    simpa [invoke,hc,cold,warm,hi,guard,launch,limit] using hl

end Functional.Wasm
