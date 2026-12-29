import SourceShim.Plan

namespace SourceShim
open HostSources
open KeyValue (Input)

theorem generated {a : Int32} (ok : Allowed a) {g} (yes : g ≠ .denied) (i s) :
    Summary (generate g i s a.toInt.toNat)
      (record [.enter true] (fetch g i s a.toInt.toNat)) := by
  cases g with
  | denied => contradiction
  | fixed x =>
    rw [generate,fetch,consumed]
    have d := delivery i s.resource (seeded x a.toInt.toNat)
      (by rw [exact_length]; exact small ok) (.fixed (advance (count a.toInt.toNat) x)) true
    rw [exact_length] at d
    exact d
  | live =>
    simp only [generate,offered,fetch]
    cases h : s.entropy with
    | error k => exact ⟨rfl,rfl⟩
    | data xs =>
      simp only
      split
      · rename_i full
        rw [←full]
        exact delivery i s.resource xs (by rw [full]; exact small ok) .live false
      · exact ⟨rfl,rfl⟩

theorem meaning (g i s a) :
    Summary (predict g i s a) (draw g i s a) := by
  unfold predict
  split
  · subst g; rw [denied]; exact ⟨rfl,rfl⟩
  rename_i yes
  split
  · rename_i lo
    rw [invalid yes (by unfold Allowed; omega)]
    split <;> exact ⟨rfl,rfl⟩
  rename_i lo
  split
  · rename_i hi
    rw [invalid yes (by unfold Allowed; omega)]
    split <;> exact ⟨rfl,rfl⟩
  rename_i hi
  have ok : Allowed a := by unfold Allowed; omega
  rw [granted yes ok]
  exact generated ok yes _ _

def Plan.path (d : Plan) := visits d.route

theorem Plan.full {d y} (h : Summary d y) : d.log d.path = y.log ∧
    d.code = y.code ∧ d.next = y.next ∧ d.after = y.after := by
  rw [←h.2]
  simp only [Plan.log,path,(executes _).2,interpret]
  exact ⟨trivial,trivial,trivial,trivial⟩

def Plan.result (d : Plan) (vs : List Visit) : Option Result :=
  if Tag.returned ∈ tags vs then some (interpret d (tags vs)) else none

theorem reply_at {d y vs} (h : Summary d y) (sub : vs <+: d.path) :
    d.result vs = if vs = d.path then some y else none := by
  simp only [Plan.result,terminal sub,Plan.path]
  split
  · rename_i eq
    rw [eq,(executes _).2,h.2]
  · rfl

def runDraw (program : Graph) (g : Generator) (i : Input) (s : Service)
    (a : Int32) (fuel : Nat) : Option Result :=
  let d := predict g i s a
  (walk program d.route fuel).bind d.result

theorem draw_exact (g i s a n) :
    runDraw graph g i s a n =
    if (predict g i s a).path.length ≤ n then some (draw g i s a) else none := by
  have ok := reply_at (meaning g i s a) (List.prefix_refl _)
  rw [if_pos rfl] at ok
  simp only [runDraw,budget,Plan.path]
  split
  · exact ok
  · rfl

theorem completed (g i s a) :
    runDraw graph g i s a bound = some (draw g i s a) := by
  have full := reply_at (meaning g i s a) (List.prefix_refl _)
  rw [if_pos rfl] at full
  simp only [runDraw,(executes _).1]
  exact full

end SourceShim
