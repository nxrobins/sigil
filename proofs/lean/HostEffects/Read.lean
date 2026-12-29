import HostEffects.Bundle

namespace HostEffects
open CsvRead

structure Placed (r : Request) (mem : Memory) (fuel : Nat) : Prop where
  path : Holds mem 1024 r.input
  space : r.bump ≤ memoryLimit
  word : fuel < 18446744073709551616

variable {b : Bundle} {w : World} {r : Request} {mem : Memory} {fuel : Nat}

theorem mediated {rep es} (run : replay b.csv r w mem fuel = some rep)
    (blocked : ∀ name obj, ¬Allowed r w name obj) (cut : es <+: rep.events) :
    ∀ e ∈ es, mediationOnly e = true := by
  have guest := (consistent run).2
  rw [total] at guest
  cases h : mediate r w with
  | none =>
    simp [h,Option.elim] at guest
    subst rep
    simp [Report.events] at cut
    simp [cut]
  | some hist =>
    have equal : rep.events = hist.events := by
      simp [h,Option.elim] at guest
      subst rep
      unfold describe
      cases hist.result <;> rfl
    rw [equal] at cut
    exact restricted h blocked cut

/-- A category denial precludes the call. Resolution and the host's
    decision on the actual path are different observable steps. -/
structure ReadLaw (b : Bundle) (r : Request) (w : World) (mem : Memory)
    (fuel : Nat) : Prop where
  category : r.category = false → replay b.csv r w mem fuel = some .refused
  denied : ∀ rep es, replay b.csv r w mem fuel = some rep →
    (∀ s o, ¬Allowed r w s o) → es <+: rep.events →
    ∀ e ∈ es, mediationOnly e = true
  pending : ∀ s o, r.category = true → Allowed r w s o →
    ∃ h, mediate r w = some h ∧ asking r s o <+: h.events ∧
      (∀ v, Event.reply v ∉ asking r s o) ∧ (∀ t, Event.received t ∉ asking r s o)
  changed : ∀ s o a, Allowed r w s o → (w.fetch o.path).opened = some a → a ≠ o →
    ¬ Safe r w (answer r s o (w.fetch o.path))
  stable : Stable w r → ∀ rep es, replay b.csv r w mem fuel = some rep →
    es <+: rep.events → Safe r w es
  payload : Stable w r → Placed r mem fuel → ∀ ys,
    (∃ h obs, replay b.csv r w mem fuel = some (.ran h obs (.ok ys))) ↔
    ∃ xs, Delivered r w xs ∧ xs.length < fuel ∧ ys = header xs

theorem read_law (ok : Valid b) (r w mem fuel) : ReadLaw b r w mem fuel where
  category deny := by simp [replay,ok.csv,guard,deny]
  denied _ _ run block sub := mediated run block sub
  pending _ _ cat allow := CsvRead.pending cat allow
  changed _ _ _ allow opened diff := switched allow opened diff
  stable hold _ _ run sub := safe_cut hold run sub
  payload stable placed ys := by
    rw [payload_iff stable placed.path placed.space placed.word]
    exact and_iff_right (only_original.mp ok.csv)

def Observed (b : Bundle) (r : Request) (w : World) (mem : Memory) (fuel : Nat)
    (xs : Bytes) : Prop :=
  ∃ h, mediate r w = some h ∧ h.result = .data r.bump xs ∧
    replay b.csv r w mem fuel = some (.ran h
      ⟨.result (packed r.bump (header xs).length),xs.length+1,(remember r.bump xs).reverse⟩
      (.ok (header xs))) ∧
    ∀ prefixEvents, prefixEvents <+: h.events → Safe r w prefixEvents

theorem observation (ok : Valid b) (pos : Placed r mem fuel) (stable : Stable w r)
    {xs} (delivery : Delivered r w xs) (paid : xs.length < fuel) :
    Observed b r w mem fuel xs := by
  obtain ⟨h,call,result,run⟩ := required mem fuel stable delivery
  refine ⟨h,call,result,?_,fun _ => every_prefix call stable⟩
  rw [CsvRead.exact (only_original.mp ok.csv) pos.path pos.space pos.word]
  simpa only [if_pos paid,Nat.min_eq_left paid,List.take_of_length_le (Nat.le_of_lt paid)]
    using run

theorem unique_delivery {xs ys} (x : Observed b r w mem fuel xs) {mem' fuel'}
    (y : Observed b r w mem' fuel' ys) : xs = ys := by
  obtain ⟨_,hx,rx,_⟩ := x
  obtain ⟨_,hy,ry,_⟩ := y
  cases Option.some.inj (hx.symm.trans hy)
  exact (Response.data.inj (rx.symm.trans ry)).2

end HostEffects
