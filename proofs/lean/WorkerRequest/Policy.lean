import WorkerRequest.Fields

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def magic : Bytes := [83,73,71,73,76,45,70,67,80,1]

def kind : Reader Contract
  | 1 :: rest => some (.echo,rest)
  | 2 :: rest => some (.firstLine,rest)
  | _ => none

theorem kind_iff (xs : Bytes) (ct : Contract) (rest : Bytes) :
    kind xs = some (ct,rest) ↔ xs = label ct :: rest := by
  cases xs with
  | nil => simp [kind]
  | cons b bs =>
    cases ct <;> unfold kind <;> split <;> simp_all [label]

def policy (xs : Bytes) : Option (Policy × Bytes) := do
  let start ← consume magic xs
  let (ct,left) ← kind start
  let (gen,limits) ← word 8 left
  let (size,cap) ← word 2 limits
  let (maxFuel,tail) ← word 8 cap
  if gen ≠ 0 ∧ size ≤ 4096 ∧ sufficient ct size ≤ maxFuel then
    some (⟨ct,gen,size,maxFuel⟩,tail)
  else none

theorem policy_iff (xs : Bytes) (p : Policy) (rest : Bytes) :
    policy xs = some (p,rest) ↔ p.Valid ∧ xs = header p ++ rest := by
  unfold policy
  constructor
  · intro ok
    obtain ⟨s,read,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ct,l,t,h⟩ := (following ..).mp h
    obtain ⟨gen,m,a,h⟩ := (following ..).mp h
    obtain ⟨size,n,b,h⟩ := (following ..).mp h
    obtain ⟨cap,k,c,h⟩ := (following ..).mp h
    simp only at h
    split at h
    · rename_i checks
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨g,gx⟩ := (word_iff ..).mp a
      obtain ⟨_,sx⟩ := (word_iff ..).mp b
      obtain ⟨f,fx⟩ := (word_iff ..).mp c
      refine ⟨⟨Nat.pos_of_ne_zero checks.1,g,checks.2.1,checks.2.2,f⟩,?_⟩
      rw [(consume_iff ..).mp read,(kind_iff ..).mp t,gx,sx,fx]
      simp [header,magic]
    · contradiction
  · rintro ⟨valid,rfl⟩
    let k := be 8 p.ceiling ++ rest
    let n := be 2 p.limit ++ k
    let m := be 8 p.generation ++ n
    apply Option.bind_eq_some_iff.mpr
    refine ⟨label p.required :: m, (consume_iff ..).mpr ?_,?_⟩
    · simp [header,magic,m,n,k]
    apply (following ..).mpr
    refine ⟨p.required,m,(kind_iff ..).mpr rfl,?_⟩
    apply (following ..).mpr
    refine ⟨p.generation,n,(word_iff ..).mpr ⟨valid.2.1,rfl⟩,?_⟩
    apply (following ..).mpr
    refine ⟨p.limit,k,(word_iff ..).mpr ⟨by have := valid.2.2.1; omega,rfl⟩,?_⟩
    apply (following ..).mpr
    refine ⟨p.ceiling,rest,(word_iff ..).mpr ⟨valid.2.2.2.2,rfl⟩,?_⟩
    simp [Nat.ne_of_gt valid.1,valid.2.2.1,valid.2.2.2.1]
end WorkerRequest
