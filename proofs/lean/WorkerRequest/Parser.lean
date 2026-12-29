import WorkerRequest.Operation

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Only the visible success/failure distinction is modeled. We check
    policy ranges as soon as we have the header, and finish all syntactic
    and subject checks before looking up a build or fresh compilation. -/
def parse (xs : Bytes) : Option Packet := do
  if xs.length > 4330754 then none else
  let head ← consume version xs
  let (random,afterNonce) ← nonce head
  let (op,companion) ← byte afterNonce
  let (p,afterHeader) ← policy companion
  let (digests,fields) ← block 160 afterHeader
  let (name,sourceField) ← bounded 1024 fields
  let (source,recordField) ← bounded 65536 sourceField
  let (record,certField) ← bounded 4194304 recordField
  let (cert,command) ← bounded 65536 certField
  let action ← operation p op command
  if name.toByteArray.validateUTF8 ∧ 0 ∉ name ∧ name ≠ [] ∧
      source.toByteArray.validateUTF8 ∧ record ≠ [] ∧ cert ≠ [] then
    some ⟨random,⟨p,name,source,digests⟩,record,cert,action⟩
  else none

theorem parsed {xs : Bytes} {x : Packet} (read : parse xs = some x) :
    Good x ∧ xs = wire x := by
  unfold parse at read
  split at read
  · contradiction
  obtain ⟨head,v,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨random,s,a,h⟩ := (following ..).mp h
  obtain ⟨op,t,b,h⟩ := (following ..).mp h
  obtain ⟨p,u,c,h⟩ := (following ..).mp h
  obtain ⟨digests,w,d,h⟩ := (following ..).mp h
  obtain ⟨name,y,e,h⟩ := (following ..).mp h
  obtain ⟨source,z,f,h⟩ := (following ..).mp h
  obtain ⟨record,i,g,h⟩ := (following ..).mp h
  obtain ⟨cert,j,k,h⟩ := (following ..).mp h
  obtain ⟨action,m,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i check
    cases h
    have hp := (policy_iff ..).mp c
    have hd := (block_iff ..).mp d
    have nameOK := (bounded_iff 1024 (by decide) ..).mp e
    have sourceOK := (bounded_iff 65536 (by decide) ..).mp f
    have recordOK := (bounded_iff 4194304 (by decide) ..).mp g
    have certOK := (bounded_iff 65536 (by decide) ..).mp k
    obtain ⟨terms,codeEq,body⟩ := (operation_iff hp.1 ..).mp m
    refine ⟨⟨⟨hp.1,hd.1⟩,nameOK.1,sourceOK.1,recordOK.1,certOK.1,check,terms⟩,?_⟩
    rw [(consume_iff ..).mp v,(nonce_iff ..).mp a,(byte_iff ..).mp b,hp.2,hd.2,
      nameOK.2,sourceOK.2,recordOK.2,certOK.2,body,← codeEq]
    simp only [wire,Frozen.original,Approval.put,List.append_assoc]
  · contradiction

theorem reconstruct {x : Packet} (ok : Good x) : parse (wire x) = some x := by
  rcases x with ⟨random,⟨p,name,source,digests⟩,record,cert,action⟩
  have bound := wire_bound ok
  obtain ⟨⟨hp,ds⟩,ns,ss,rs,cs,subject,terms⟩ := ok
  let cf := field cert (suffix action)
  let rf := field record cf
  let sf := field source rf
  let nf := field name sf
  let rest := header p ++ (digests ++ nf)
  let start := random.val ++ (code action :: rest)
  unfold parse
  rw [if_neg (Nat.not_lt_of_ge bound)]
  apply Option.bind_eq_some_iff.mpr
  refine ⟨start,(consume_iff ..).mpr ?_,?_⟩
  · simp only [wire,start,rest,nf,sf,rf,cf,Approval.put,Frozen.original,List.append_assoc]
  apply (following ..).mpr
  refine ⟨random,code action :: rest,(nonce_iff ..).mpr rfl,?_⟩
  apply (following ..).mpr
  refine ⟨code action,rest,(byte_iff ..).mpr rfl,?_⟩
  apply (following ..).mpr
  refine ⟨p,digests ++ nf,(policy_iff ..).mpr ⟨hp,rfl⟩,?_⟩
  apply (following ..).mpr
  refine ⟨digests,nf,(block_iff ..).mpr ⟨ds,rfl⟩,?_⟩
  apply (following ..).mpr
  refine ⟨name,sf,(bounded_iff 1024 (by decide) ..).mpr ⟨ns,rfl⟩,?_⟩
  apply (following ..).mpr
  refine ⟨source,rf,(bounded_iff 65536 (by decide) ..).mpr ⟨ss,rfl⟩,?_⟩
  apply (following ..).mpr
  refine ⟨record,cf,(bounded_iff 4194304 (by decide) ..).mpr ⟨rs,rfl⟩,?_⟩
  apply (following ..).mpr
  refine ⟨cert,suffix action,(bounded_iff 65536 (by decide) ..).mpr ⟨cs,rfl⟩,?_⟩
  apply Option.bind_eq_some_iff.mpr
  refine ⟨action,(operation_iff hp ..).mpr ⟨terms,rfl,rfl⟩,?_⟩
  exact if_pos subject

theorem parse_iff (xs : Bytes) (x : Packet) :
    parse xs = some x ↔ Good x ∧ xs = wire x := by
  exact ⟨parsed,fun ⟨good,eq⟩ => eq.symm ▸ reconstruct good⟩

theorem unique {x y : Packet} (left : Good x) (right : Good y)
    (eq : wire x = wire y) : x = y :=
  Option.some.inj ((reconstruct left).symm.trans ((parse_iff _ y).mpr ⟨right,eq⟩))
end WorkerRequest
