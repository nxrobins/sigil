import DirectCalls.Protocol
import DirectCalls.Locality

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace Example

-- A helper calls the encoder and decoder in order. Its second call
-- overwrites its argument. A client invokes that helper twice.
def sequence (i j : Nat) : Fn :=
  ⟨[0,0],[⟨[.call 1 i 0,.call 1 j 1],.ret 1⟩]⟩

def middleEvents (x : Nat) : List Token :=
  let y := (Codec.digit x).val
  [.enter 0 x,.leave 0 y,.enter 1 y,.leave 1 x]

def one (x : Nat) := Token.enter 2 x :: (middleEvents x ++ [.leave 2 x])

def identity (f : Nat → List Token) : Contract :=
  ⟨1,(List.range 64).map fun x => ⟨x,f x⟩⟩

def wrapper : Definition := ⟨sequence 0 1,identity middleEvents⟩
def client : Definition := ⟨sequence 2 2,identity fun x => one x ++ one x⟩
def library : Graph := [provider .encode,provider .decode,wrapper]
def saved := pin library client

theorem checked : (check library client saved).isSome = true := by decide +kernel

theorem row {x} (h : x < 64) :
    client.spec.lookup x = some ⟨x,one x ++ one x⟩ := by
  simp [client,identity,Contract.lookup,h]

theorem run_all {x} (h : x < 64) :
    ∃ f, check library client saved = some f ∧
    ∀ s, (f x s = .ok x ⟨s.left-6,(one x ++ one x).reverse ++ s.past⟩ ↔ 6 ≤ s.left) ∧
      (s.left < 6 → Refusal (one x ++ one x) s (f x s)) := by
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp checked
  have valid := verify hf
  refine ⟨_,hf,fun s => ⟨?_,valid.refusal _ _ (row h) s⟩⟩
  rw [valid.returns _ _ (row h)]
  exact ⟨And.left,fun enough => ⟨enough,rfl,rfl⟩⟩

theorem indirect : Reaches library (refs client.code) 0 :=
  .edge (i := 2) (.initial (by decide +kernel)) (by decide +kernel)

theorem revision (n : Nat) (diff : n ≠ 1) :
    let d := provider .encode
    let updated := {d with spec.revision := n}
    check [updated,provider .decode,wrapper] client saved = none := by
  obtain ⟨_,hf⟩ := Option.isSome_iff_exists.mp checked
  apply stale hf indirect
  intro eq
  have same := congrArg (fun d : Definition => d.spec.revision) (Option.some.inj eq)
  exact diff same.symm

theorem unrelated (e : Definition) (f) (ok : check library client saved = some f)
    (builds : ∃ l, build (library ++ [e]) = some l) :
    check (library ++ [e]) client saved = some f := by
  apply (Locality.exact_reuse ok _ _).mpr
  refine ⟨builds,rfl,fun i path => ?_⟩
  obtain ⟨d,found,_⟩ := (verify ok).dependencies i path
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]

end Example

end DirectCalls
