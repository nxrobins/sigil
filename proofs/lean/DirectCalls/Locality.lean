import DirectCalls.Nesting

namespace DirectCalls.Locality
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Syntactic support overapproximates even queries in unreachable branches
-- and continuations following arbitrary child results.
inductive Supported (f : Fn) : Plan → Prop where
  | bad : Supported f .bad
  | ret (v) : Supported f (.ret v)
  | ask {i x next} : i ∈ refs f → (∀ y, Supported f (next y)) → Supported f (.ask i x next)

theorem local_actions {f ops k} (r : Regs) (kont : ∀ q, Supported f (k q))
    (all : ∀ d i x, Op.call d i x ∈ ops → i ∈ refs f) :
    Supported f (actions ops r k) := by
  induction ops generalizing r with
  | nil => exact kont r
  | cons op ops ih =>
    have rest (q) := ih q (fun d i x h => all d i x (List.mem_cons_of_mem _ h))
    cases op with
    | call d i x =>
      rw [actions]
      split
      · exact .bad
      exact .ask (all d i x List.mem_cons_self) fun _ => rest _
    | _ =>
      rw [actions]
      · split <;> first | exact .bad | exact rest _
      simp

theorem local_route (f : Fn) (n pc r) : Supported f (route f n pc r) := by
  induction n generalizing pc r with
  | zero => exact .bad
  | succ n ih =>
    rw [route]
    split
    · exact .bad
    rename_i b here
    apply local_actions
    · intro q
      cases b.exit <;> repeat' first | exact .bad | exact .ret _ | exact ih _ _ | split
    intro d i x h
    exact List.mem_flatMap.mpr ⟨b,List.mem_of_getElem? here,
      List.mem_filterMap.mpr ⟨.call d i x,h,rfl⟩⟩

theorem local_body (f : Fn) (x) : Supported f (body f x) := by
  unfold body
  split
  · split <;> first | exact .bad | exact .ret _
  exact local_route ..

theorem same_inference {f p} (support : Supported f p) {first second : Oracle}
    (eq : ∀ i ∈ refs f, first i = second i) :
    inferRow first p = inferRow second p := by
  induction support with
  | bad | ret => rfl
  | ask edge _ ih =>
    simp only [inferRow,eq _ edge,ih]

theorem same_lookup {g u f} (h : Unchanged g u (refs f)) (i) (edge : i ∈ refs f) :
    lookup g i = lookup u i := by
  funext x
  rw [lookup,lookup,h i (.initial edge)]

theorem same_shape {g u f} (eq : Unchanged g u (refs f))
    (valid : shape f g.length = true) : shape f u.length = true := by
  simp only [shape,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid ⊢
  refine ⟨valid.1,fun i edge => ?_⟩
  have old : g[i]? = some (g[i]'(valid.2 i edge)) := List.getElem?_eq_getElem _
  rw [eq i (.initial edge)] at old
  exact (List.getElem?_eq_some_iff.mp old).choose

theorem same_check {g u d} (h : Unchanged g u (refs d.code))
    (old : validates (lookup g) g.length d = true) :
    validates (lookup u) u.length d = true := by
  simp only [validates,Bool.and_eq_true,List.all_eq_true] at old ⊢
  refine ⟨⟨same_shape h old.1.1,old.1.2⟩,fun x mem => ?_⟩
  unfold checkRow
  rw [←same_inference (local_body d.code x) (same_lookup h)]
  exact old.2 x mem

-- A new library must still validate independently. For a saved client,
-- this characterization needs no additional assumption about its recheck.
theorem exact_reuse {g d saved exec} (ok : check g d saved = some exec) (u e) :
    check u e saved = some exec ↔
    (∃ l, build u = some l) ∧ e = d ∧ Unchanged g u (refs d.code) := by
  constructor
  · intro h
    obtain ⟨built,_,unchanged⟩ := (refresh_iff ok u e).mp ⟨_,h⟩
    exact ⟨built,unchanged⟩
  rintro ⟨built,rfl,eq⟩
  have old := verify ok
  have test := same_check eq old.proof
  obtain ⟨other,accepted⟩ := (refresh_iff ok u e).mpr ⟨built,test,rfl,eq⟩
  rwa [exchange_clients old (verify accepted) rfl]

theorem any_reuse {g d saved exec} (ok : check g d saved = some exec) (u e) :
    (∃ result, check u e saved = some result) ↔ check u e saved = some exec := by
  rw [refresh_iff ok,exact_reuse ok]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,by
    rintro ⟨built,rfl,eq⟩
    exact ⟨built,same_check eq (verify ok).proof,rfl,eq⟩⟩

theorem rejected {g d saved exec} (ok : check g d saved = some exec) (u e) :
    check u e saved = none ↔
      build u = none ∨ e ≠ d ∨ ∃ i, Reaches g (refs d.code) i ∧ g[i]? ≠ u[i]? := by
  classical
  rw [←Option.not_isSome_iff_eq_none,Option.isSome_iff_exists,any_reuse ok,exact_reuse ok]
  constructor
  · intro failed
    cases h : build u with
    | none => exact Or.inl rfl
    | some l =>
      by_cases ne : e ≠ d
      · exact Or.inr (Or.inl ne)
      refine Or.inr (Or.inr (Classical.byContradiction fun no => ?_))
      exact failed ⟨⟨l,h⟩,Classical.byContradiction ne,fun i path =>
        Classical.byContradiction fun diff => no ⟨i,path,diff⟩⟩
  rintro bad ⟨⟨l,built⟩,eq,kept⟩
  rcases bad with broken|changed|⟨i,path,diff⟩
  · rw [broken] at built
    contradiction
  · exact changed eq
  exact diff (kept i path)

end DirectCalls.Locality
