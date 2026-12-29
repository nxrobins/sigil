import DirectCalls.Ticket

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A request fixes the root code and its independently supplied contract.
-- Rebuild all active definitions before consulting a saved caller proof.
structure Certificate where
  ticket : Ticket
  claim : Contract
deriving DecidableEq, Repr

def pin (g : Graph) (d : Definition) : Certificate := ⟨snapshot g d.code,d.spec⟩

def check (g : Graph) (d : Definition) (saved : Certificate) : Option (Nat → Ledger → Finish) :=
  match build g with
  | none => none
  | some l => if saved = pin g d ∧ validates (lookup g) g.length d = true then
      some (activate l.execute d) else none

structure Valid (g : Graph) (d : Definition) (saved : Certificate)
    (exec : Nat → Ledger → Finish) : Prop where
  exactPin : saved = pin g d
  graph : ∃ l, build g = some l ∧ Sound l ∧ l.graph = g ∧ exec = activate l.execute d
  proof : validates (lookup g) g.length d = true
  dependencies : ∀ i, Reaches g (refs d.code) i →
    ∃ e, g[i]? = some e ∧ (i,some e) ∈ saved.ticket.cells ∧
      validates (lookup (g.take i)) i e = true
  preconditions : ∀ x a, d.spec.lookup x = some a → Checked (lookup g) (body d.code x) a
  returns : ∀ x a, d.spec.lookup x = some a → ∀ s y w, exec x s = .ok y w ↔
      due a.events ≤ s.left ∧ y = a.value ∧ w = advance s a.events
  refusal : ∀ x a, d.spec.lookup x = some a → ∀ s, s.left < due a.events →
    Refusal a.events s (exec x s)
  outside : ∀ x, d.spec.rows.length ≤ x → ∀ s, exec x s = .fault

theorem verify {g d saved exec} (ok : check g d saved = some exec) :
    Valid g d saved exec := by
  unfold check at ok
  cases found : build g with
  | none => rw [found] at ok; contradiction
  | some l =>
    simp [found] at ok
    obtain ⟨⟨rfl,good⟩,rfl⟩ := ok
    obtain ⟨sound,rfl⟩ := build_sound found
    refine ⟨rfl,⟨l,found,sound,rfl,rfl⟩,good,?_,fun _ _ row => (checkedRow good row).2,?_,?_,?_⟩
    · intro i path
      have lt := bounded sound.ordered (fun _ => earlier good) path
      have eq := List.getElem?_eq_getElem lt
      exact ⟨_,eq,(cell sound.ordered).mpr ⟨path,eq⟩,sound.localCheck _ _ eq⟩
    · intro x a row s y w
      rw [activation good sound.realizes row,issue_iff]
    · intro x a row s low
      rw [activation good sound.realizes row]
      exact underfunded _ _ _ low
    intro x out s
    rw [activate,if_neg (Nat.not_lt.mpr out)]

theorem refresh_iff {g d saved exec} (ok : check g d saved = some exec) (u e) :
    (∃ run, check u e saved = some run) ↔
    (∃ l, build u = some l) ∧ validates (lookup u) u.length e = true ∧
    e = d ∧ Unchanged g u (refs d.code) := by
  obtain ⟨rfl,⟨l,_,old,rfl,_⟩,_⟩ := verify ok
  constructor
  · rintro ⟨run,h⟩
    obtain ⟨eq,⟨k,built,new,rfl,_⟩,test,_⟩ := verify h
    have a := (reuse_iff old.ordered new.ordered (f := d.code) (p := e.code)).mp
      (decide_eq_true (congrArg Certificate.ticket eq))
    have b : d.spec = e.spec := congrArg Certificate.claim eq
    exact ⟨⟨_,built⟩,test,by cases e; cases d; simp_all,a.2⟩
  rintro ⟨⟨k,built⟩,test,rfl,stable⟩
  obtain ⟨new,rfl⟩ := build_sound built
  have eq := of_decide_eq_true ((reuse_iff old.ordered new.ordered).mpr
    (And.intro (rfl : e.code = e.code) stable))
  exact ⟨activate k.execute e,by simp [check,built,pin,eq,test]⟩

theorem stale {g d saved exec} (ok : check g d saved = some exec) {u i}
    (path : Reaches g (refs d.code) i) (change : g[i]? ≠ u[i]?) (e) :
    check u e saved = none := by
  cases h : check u e saved with
  | none => rfl
  | some r =>
    have a := (refresh_iff ok u e).mp ⟨r,h⟩
    exact (change (a.2.2.2 i path)).elim

end DirectCalls
