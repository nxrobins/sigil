import CsvRead.Protocol

namespace CsvRead
open Event

variable {r : Request} {w : World} {s : String} {o : Object} {h : History}

theorem After.begins (a : After r w s o h) :
    answer r s o (w.fetch o.path) <+: h.events := by
  cases a with
  | unopened ht | short ht | large ht _ | reserve ht _ _ | copy ht _ _ | success ht _ _ =>
    rw [ht]
    first
      | exact List.prefix_append _ _
      | exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem After.only (a : After r w s o h) :
    (∀ p, read p ∈ h.events → p = o.path) ∧
    (∀ t, received t ∈ h.events → t = w.fetch o.path) := by
  cases a with
  | unopened ht | short ht | large ht _ | reserve ht _ _ | copy ht _ _ | success ht _ _ =>
    simp [finish, answer, asking, prelude, ht]

theorem past {es ys zs : List Event} {e : Event}
    (init : ys ++ [e] <+: zs) (cut : es <+: zs)
    (seen : e ∈ es) (first : e ∉ ys) : ys ++ [e] <+: es := by
  rcases List.prefix_or_prefix_of_prefix init cut with yes | before
  · exact yes
  rcases List.prefix_or_prefix_of_prefix ((List.prefix_append ys [e]).trans init) cut with a | b
  · have ne : ys ≠ es := by rintro rfl; contradiction
    have lt := a.length_le
    have le := before.length_le
    have neq : ys.length ≠ es.length := fun eq => ne (a.eq_of_length eq)
    have same := before.eq_of_length (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
    rw [← same]
    exact ⟨[],by simp⟩
  · exact False.elim (first (b.subset seen))

/-- Even a cut immediately after the request, without a transfer or a
    reply, must already contain the successful lookup and permission test. -/
def Safe (r : Request) (w : World) (es : List Event) : Prop :=
  (∀ p, read p ∈ es → ∃ s o, Allowed r w s o ∧ p = o.path ∧ asking r s o <+: es) ∧
  (∀ t, received t ∈ es → ∃ s o, Allowed r w s o ∧ t = w.fetch o.path ∧
    answer r s o t <+: es ∧ (∀ actual, t.opened = some actual → actual = o))

theorem every_prefix (m : mediate r w = some h) (stable : Stable w r)
    {es} (cut : es <+: h.events) : Safe r w es := by
  obtain ⟨_,law⟩ := exact_history.mp m
  cases law with
  | reading ok a =>
    refine ⟨?_,?_⟩
    · intro p member
      obtain rfl := (a.only.1 p (cut.subset member)).symm
      exact ⟨_,_,ok,rfl,past ((List.prefix_append _ _).trans a.begins) cut member
        (by simp [prelude])⟩
    · intro t member
      obtain rfl := a.only.2 t (cut.subset member)
      exact ⟨_,_,ok,rfl,past a.begins cut member (by simp [asking,prelude]),
        fun obj => stable _ _ obj ok.decoded ok.resolved ((allows_iff ..).mpr ok.root)⟩
  | _ =>
    constructor <;> intro p member <;> have impossible := cut.subset member <;>
      simp [finish,prelude] at impossible

theorem no_payload (m : mediate r w = some h) (stable : Stable w r)
    (deny : ∀ s o, ¬Allowed r w s o) {es} (cut : es <+: h.events) :
    (∀ p, read p ∉ es) ∧ (∀ t, received t ∉ es) := by
  obtain ⟨a,b⟩ := every_prefix m stable cut
  constructor
  · intro p hp
    obtain ⟨s,o,ok,_⟩ := a p hp
    exact deny s o ok
  · intro t ht
    obtain ⟨s,o,ok,_⟩ := b t ht
    exact deny s o ok

theorem pending (cat : r.category = true) (ok : Allowed r w s o) :
    ∃ h, mediate r w = some h ∧ asking r s o <+: h.events ∧
      (∀ v, reply v ∉ asking r s o) ∧ (∀ t, received t ∉ asking r s o) := by
  have a := classified ok
  exact ⟨_,exact_history.mpr ⟨cat, .reading ok a⟩,
    (List.prefix_append _ _).trans a.begins, by simp [asking,prelude], by simp [asking,prelude]⟩

/-- Independent domain. The bytes are whatever the authorized operation
    actually delivered. They need not match an earlier file-size estimate. -/
structure Delivered (r : Request) (w : World) (xs : Bytes) : Prop where
  category : r.category = true
  origin : ∃ s o, Allowed r w s o ∧ w.fetch o.path = .complete o xs
  fits : xs.length ≤ fileLimit
  stored : w.store = .written

theorem delivered {p xs} (stable : Stable w r) :
    (∃ h, mediate r w = some h ∧ h.result = .data p xs) ↔ p = r.bump ∧ Delivered r w xs := by
  constructor
  · rintro ⟨h,m,result⟩
    obtain ⟨cat,law⟩ := exact_history.mp m
    cases law with
    | reading ok a =>
      cases a with
      | success ht lim stored =>
        change Response.data _ _ = _ at result
        cases result
        have eq := stable _ _ _ ok.decoded ok.resolved ((allows_iff ..).mpr ok.root)
          (by rw [ht]; rfl)
        exact ⟨rfl,cat,⟨_,_,ok,by rw [ht,eq]⟩,lim,stored⟩
      | _ => contradiction
    | _ => contradiction
  · rintro ⟨rfl,cat,⟨s,o,ok,ht⟩,lim,stored⟩
    exact ⟨_,exact_history.mpr ⟨cat,.reading ok (.success ht lim stored)⟩,rfl⟩

end CsvRead
