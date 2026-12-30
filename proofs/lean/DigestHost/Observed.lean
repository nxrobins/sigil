import DigestHost.Delivery

namespace DigestHost
open KeyValue (Resource Input pack output Space grow)
open Listing (stop Stop linear)

def observable (c : Call) (f : Filter) (sent : Bool) :=
  (if f.compiled && f.entry then [Trace.entryNotRequired c.k.name] else []) ++
    if f.compiled && f.exit && sent then [done c] else []

variable {p : Package} {c a b : Call} {r s : Resource} {f : Filter}
  {e l m : Evidence} {v x y : View}

theorem success_stop (c r) :
    stop c r (plan c) = .delivered ↔ ∃ xs, Success c r xs := by
  simp only [← delivered_iff]
  cases plan c with
  | exports | invalid => simp [stop]
  | accepted xs => simp [stop]

theorem observed (ok : verify p c r f e = some v) :
    e.diagnostics = observable c f (decide (0 ≤ v.value)) := by
  have h := (iff_success ok).trans (success_stop c r).symm
  simp only [propext h]
  obtain ⟨_,rfl,_,_⟩ := verified.mp ok
  obtain ⟨on,a,b⟩ := f
  cases plan c with
  | exports | invalid => cases on <;> cases a <;> cases b <;> rfl
  | accepted xs =>
    simp only [expected,history,pre,effects,stop]
    split <;> cases on <;> cases a <;> cases b <;> rfl

theorem disabled (ok : verify p c r f e = some v) (h : f.compiled = false) :
    e.diagnostics = [] := by simp [observed ok,observable,h]

theorem failed (ok : verify p c r f e = some v) (bad : v.value < 0) :
    e.diagnostics = if f.compiled && f.entry then [.entryNotRequired c.k.name] else [] := by
  simp [observed ok,observable,Int.not_le.mpr bad]

theorem exit_value (ok : verify p c r f e = some v) (yes : 0 ≤ v.value)
    (on : f.compiled = true) (enabled : f.exit = true) :
    e.diagnostics = (if f.entry then [Trace.entryNotRequired c.k.name] else []) ++
      [.exit c.k.name v.value c.k.size] := by
  obtain ⟨xs,success⟩ := (iff_success ok).mp yes
  rw [observed ok,decide_eq_true yes]
  simp [on,enabled,observable,done,(packed ok success).1]

theorem paired (left : verify p a r f l = some x) (right : verify p b s f m = some y)
    (same : a.k = b.k) (aligned : a.input.bump = b.input.bump)
    (outcome : 0 ≤ x.value ↔ 0 ≤ y.value) :
    l.diagnostics = m.diagnostics := by
  rw [observed left,observed right]
  simp only [observable,done,same,aligned,propext outcome]

theorem bump_visible (left : verify p a r f l = some x) (right : verify p b s f m = some y)
    (same : a.k = b.k) (one : 0 ≤ x.value) (two : 0 ≤ y.value)
    (on : f.compiled = true) (enabled : f.exit = true) :
    l.diagnostics = m.diagnostics ↔ a.input.bump = b.input.bump := by
  rw [exit_value left one on enabled,exit_value right two on enabled,same]
  obtain ⟨u,good⟩ := (iff_success left).mp one
  obtain ⟨z,other⟩ := (iff_success right).mp two
  simp [(packed left good).1,(packed right other).1,same,
    pack,KeyValue.word]
  omega

theorem length_visible (left : verify p a r f l = some x) (right : verify p b s f m = some y)
    (same : a.k = b.k) (one : 0 ≤ x.value) (two : 0 ≤ y.value)
    (on : f.compiled = true) (enabled : f.exit = true)
    (startA : a.input.bump = 1024 + a.arg.len.toInt.toNat)
    (startB : b.input.bump = 1024 + b.arg.len.toInt.toNat) :
    l.diagnostics = m.diagnostics ↔ a.arg.len.toInt.toNat = b.arg.len.toInt.toNat := by
  rw [bump_visible left right same one two on enabled,startA,startB,Nat.add_left_cancel_iff]

theorem copy_fault (ok : verify p c r f e = some v) {xs}
    (hit : plan c = .accepted xs) (space : Space c.input r (c.input.bump + c.k.size))
    (set : r.canBump = true) (bad : r.canCopy = false) :
    v.value = -500 ∧ v.after.bump = c.input.bump + c.k.size ∧
    v.after.memory = grow c.input v.after.bump ∧
    Event.compute c.k (digest c.k xs) ∈ e.actions ∧ Event.store .copy ∈ e.actions ∧
    e.diagnostics = (if f.compiled && f.entry then [.entryNotRequired c.k.name] else []) := by
  have size : c.k.size ≤ FileWrite.bodyCap := by cases c.k <;> decide
  have code : v.value = -500 := by
    rw [(verified.mp ok).2.2.1,hit]
    simp [result,output,digest_size,KeyValue.valueCap,Nat.not_lt.mpr size,space,set,bad]
  have trace := failed ok (by omega)
  refine ⟨code,?_,?_,?_,?_,trace⟩ <;>
    simp [expected,(verified.mp ok).2.1,(verified.mp ok).2.2.1,history,pre,effects,transfer,
      hit,result,output,digest_size,KeyValue.valueCap,Nat.not_lt.mpr size,space,set,bad]

end DigestHost
