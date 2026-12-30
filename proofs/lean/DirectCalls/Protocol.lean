import DirectCalls.Nesting
import CodecTyped.Evidence

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Tool)

def law (t : Tool) : List Answer :=
  (List.range (domain t)).map fun x => ⟨summary t x,[]⟩

def provider (t : Tool) : Definition := ⟨helper t,⟨1,law t⟩⟩

def implementsLaw (t : Tool) (d : Definition) :=
  decide (d.spec.rows = law t ∧ refs d.code = []) &&
  validates (lookup []) 0 d

theorem law_row (t : Tool) (x : Nat) (h : x < domain t) :
    (law t)[x]? = some ⟨summary t x,[]⟩ := by
  simp [law,h]

theorem same_law {t u : Tool} (same : t.encoder = u.encoder) :
    law t = law u := by
  unfold law domain summary
  rw [same]

theorem providers (t : Tool) : implementsLaw t (provider t) = true := by
  cases t <;> decide +kernel

theorem compatible {t u : Tool} (same : t.encoder = u.encoder) :
    implementsLaw t (provider u) = true := by
  unfold implementsLaw
  rw [same_law same]
  exact providers _

def supply (t : Tool) (d : Definition) := checkedCall t (invoke d.code)

theorem responds {t d} (ok : implementsLaw t d = true) {x} (hx : x < domain t) :
    d.spec.lookup x = some ⟨summary t x,[]⟩ ∧
    invoke d.code x = some (summary t x) ∧
    ∀ s, activate empty.execute d x s = .ok (summary t x) s := by
  simp only [implementsLaw,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lawEq,leaf⟩,checked⟩ := ok
  have row : d.spec.lookup x = some ⟨summary t x,[]⟩ := by
    rw [Contract.lookup,lawEq,law_row _ _ hx]
  have eq := infer_complete (checkedRow checked row).2
  refine ⟨row,?_,fun s => activation checked start.realizes row s⟩
  unfold body at eq
  rw [if_pos leaf] at eq
  cases h : invoke d.code x with
  | none => rw [h] at eq; contradiction
  | some y =>
    rw [h] at eq
    simp [inferRow] at eq
    exact congrArg some eq

theorem supplies {t d} (ok : implementsLaw t d = true) :
    supply t d = real t := by
  rw [agree]
  funext x
  unfold supply spec checkedCall
  split
  · exact (responds ok ‹_›).2.1
  rfl

theorem typed_target {t d} (ok : implementsLaw t d = true) :
    Codec.Typed.target t = supply t d := by
  rw [supplies ok,Codec.Typed.same_helper]

theorem active {t d} (ok : implementsLaw t d = true) :
    build [d] = some (append empty d) := by
  have a : add empty d = some (append empty d) := if_pos (Bool.and_eq_true_iff.mp ok).2
  simp [build,a]

theorem sites (t : Tool) :
    refs (entry t) = List.replicate
      (match t with | .encode => 9 | .streamEncode => 3 | .decode => 4 | .streamDecode => 1) 0 := by
  cases t <;> decide +kernel

theorem depends (t : Tool) (g : Graph) : Reaches g (refs (entry t)) 0 := by
  apply Reaches.initial
  rw [sites]
  cases t <;> decide

theorem stale_provider {t d e} (ok : implementsLaw t d = true)
    (ok' : implementsLaw t e = true) (changed : d ≠ e) (f) :
    current [e] f (snapshot [d] (entry t)) = false := by
  have hd : Ordered [d] := (build_sound (active ok)).1.ordered
  have he : Ordered [e] := (build_sound (active ok')).1.ordered
  exact invalidated hd he (depends t _) (by simpa)

end DirectCalls
