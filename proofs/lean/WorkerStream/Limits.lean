import WorkerStream.Image

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive Resource where
  | core | file | cpu | descriptors | address
deriving DecidableEq

def caps : Platform → List (Resource × Nat)
  | .linux => [(.core,0),(.file,0),(.cpu,8),(.descriptors,64),(.address,17179869184)]
  | .darwin => [(.core,0),(.file,0),(.cpu,8),(.descriptors,64)]

/-- A missing rlimit denotes infinity. A missing readback denotes a
    failed operation. A successful set must be read back exactly. -/
structure Limits where
  soft : Option Nat
  hard : Option Nat
deriving DecidableEq

structure Change where
  old : Limits
  result : Option Limits

def clamp (old : Limits) (cap : Nat) : Nat :=
  min (min (old.soft.getD cap) (old.hard.getD cap)) cap

def reduced (c : Change) (cap : Nat) : Bool :=
  let value := clamp c.old cap
  decide (c.result = some ⟨some value,some value⟩)

structure Setup where
  armed : Bool
  argc : Nat
  descriptors : Option (List String)
  change : Resource → Change

def restricted (os : Platform) (x : Setup) : Bool :=
  x.armed && x.argc == 1 && x.descriptors == some ["0","1","2","3"] &&
    (caps os).all fun (r,n) => reduced (x.change r) n

def BoundedBy (old : Limits) (n : Nat) : Prop :=
  (∀ k, old.soft = some k → n ≤ k) ∧ (∀ k, old.hard = some k → n ≤ k)

theorem clamp_le (old : Limits) (cap : Nat) :
    clamp old cap ≤ cap ∧ BoundedBy old (clamp old cap) := by
  rcases old with ⟨_|s,_|h⟩ <;> simp [clamp,BoundedBy] <;> omega

def Installed (os : Platform) (x : Setup) : Prop :=
  x.armed = true ∧ x.argc = 1 ∧ x.descriptors = some ["0","1","2","3"] ∧
  ∀ r n, (r,n) ∈ caps os →
    ∃ value, value = clamp (x.change r).old n ∧
      (x.change r).result = some ⟨some value,some value⟩ ∧
      value ≤ n ∧ BoundedBy (x.change r).old value

theorem restricted_iff (os : Platform) (x : Setup) :
    restricted os x = true ↔ Installed os x := by
  simp only [restricted,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    Prod.forall,reduced,decide_eq_true_eq,Installed]
  constructor
  · rintro ⟨⟨⟨armed,args⟩,fds⟩,all⟩
    exact ⟨armed,args,fds,fun r n mem => ⟨_,rfl,all r n mem,clamp_le ..⟩⟩
  · rintro ⟨armed,args,fds,all⟩
    refine ⟨⟨⟨armed,args⟩,fds⟩,fun r n mem => ?_⟩
    obtain ⟨_,rfl,ok,_⟩ := all r n mem
    exact ok

theorem linux_address {x : Setup} (ok : restricted .linux x = true) :
    ∃ n, (x.change .address).result = some ⟨some n,some n⟩ ∧ n ≤ 17179869184 ∧
      BoundedBy (x.change .address).old n := by
  obtain ⟨n,_,rest⟩ := ((restricted_iff ..).mp ok).2.2.2 .address 17179869184 (by simp [caps])
  exact ⟨n,rest⟩

theorem external : ∀ n, (Resource.address,n) ∉ caps .darwin := by simp [caps]
end WorkerStream
