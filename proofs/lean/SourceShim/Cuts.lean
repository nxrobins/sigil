import SourceShim.Time
import SourceShim.Random

namespace SourceShim
open HostSources
open KeyValue (Input)

theorem tagged {vs ws} (p : vs <+: ws) : tags vs <+: tags ws := (p.map _).filter _

theorem recorded {α : Type} {vs ws} (p : vs <+: ws) (f : Tag → List α) :
    (tags vs).flatMap f <+: (tags ws).flatMap f := by
  obtain ⟨ys,eq⟩ := tagged p
  rw [←eq,List.flatMap_append]
  exact List.prefix_append ..

theorem draw_cut {d y vs} (ok : Summary d y) (p : vs <+: d.path) : d.log vs <+: y.log := by
  rw [←(Plan.full ok).1]
  exact recorded p _

/-- An interrupted transfer may stop between two effects attributed to
    one block. This is a cut of the journal, not another block boundary. -/
theorem inside {d y pre v more js} (ok : Summary d y)
    (atBlock : d.path = pre ++ v :: more) (cut : js <+: d.log [v]) :
    d.log pre ++ js <+: y.log := by
  have p : pre ++ [v] <+: d.path := ⟨more,by simp [atBlock]⟩
  have whole := draw_cut ok p
  have cat : d.log (pre ++ [v]) = d.log pre ++ d.log [v] := by simp [Plan.log,tags]
  rw [cat] at whole
  obtain ⟨tail,eq⟩ := cut
  exact List.IsPrefix.trans ⟨tail,by rw [List.append_assoc,eq]⟩ whole

def Plan.generatorAt (d : Plan) (initial : Generator) (vs : List Visit) :=
  if Tag.fill ∈ tags vs then d.next else initial

def Plan.memoryAt (d : Plan) (initial : Input) (vs : List Visit) :=
  if Tag.output ∈ tags vs then d.after else initial

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Drop, return, and the diagnostic site do not commit either write.
    Every state change is already present at the last pre-return cut. -/
theorem before_draw_return (g : Generator) (i : Input) (s : Service) (a : Int32) :
    let d := predict g i s a
    d.generatorAt g d.path.dropLast = (draw g i s a).next ∧
    d.memoryAt i d.path.dropLast = (draw g i s a).after ∧
    d.result d.path.dropLast = none := by
  have splitGen (seed g n t) : Tag.fill ∈ tags (placed seed g n t).path.dropLast ↔ seed = true := by
    cases t with
    | mk stop es m c => simp only [Plan.path,placed]; cases stop <;> cases seed <;> decide +kernel
  have splitMem (seed g n t) : Tag.output ∈ tags (placed seed g n t).path.dropLast ↔
      t.stop ≠ .missing := by
    cases t with
    | mk stop es m c => simp only [Plan.path,placed]; cases stop <;> cases seed <;> decide +kernel
  have finish (r) : (visits r).dropLast ≠ visits r := by cases r <;> decide +kernel
  have unchanged (r bs) (bad : (store i r bs).stop = .missing) : (store i r bs).after = i := by
    simp only [store] at bad ⊢
    split
    · rfl
    split at bad <;> try contradiction
    split at bad <;> try contradiction
    split at bad <;> try contradiction
    split at bad <;> contradiction
  have post (seed k bs n) :
      let d := placed seed k n (store i s.resource bs)
      (seed = false → k = g) →
      d.generatorAt g d.path.dropLast = d.next ∧ d.memoryAt i d.path.dropLast = d.after := by
    intro d live
    simp only [d,Plan.generatorAt,Plan.memoryAt,splitGen,splitMem]
    constructor
    · cases seed
      · exact (live rfl).symm
      · rfl
    · split
      · rfl
      · rename_i e
        exact (unchanged _ _ (Classical.byContradiction e)).symm
  have eq := Plan.full (meaning g i s a)
  dsimp only
  rw [reply_at (meaning g i s a) (List.dropLast_prefix _),if_neg (show (predict g i s a).path.dropLast ≠ (predict g i s a).path from finish _),
    ←eq.2.2.1,←eq.2.2.2]
  simp only [and_true,eq_self]
  simp only [predict]
  split
  · simp [Plan.generatorAt,Plan.memoryAt]
  split
  · simp [Plan.generatorAt,Plan.memoryAt]
  split
  · simp [Plan.generatorAt,Plan.memoryAt]
  cases g <;> simp only [generate,offered] <;> try contradiction
  · cases s.entropy
    · simp [Plan.generatorAt,Plan.memoryAt]
    · simp only
      split
      · exact post false _ _ _ (fun _ => rfl)
      · simp [Plan.generatorAt,Plan.memoryAt]
  · exact post true _ _ _ (by simp)

end SourceShim
