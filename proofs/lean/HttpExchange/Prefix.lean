import HttpExchange.Contract


-- Path preservation adapted from the independent exchange review.
namespace HttpExchange.Prefix
open HttpHost HttpWatch
open HttpExchange.Listing (path entry legs stop piece code ending callSite)

theorem stopped (j : Job) (f : Flight) (xs : List (Flight × Reply)) :
    path j ⟨xs,some f⟩ = 0 :: (entry ++ xs.flatMap (piece j) ++
      HttpExchange.Listing.start f.intended.method f.intended.fields.length) := by
  have neq : callSite f.intended.method ≠ 6 := by cases f.intended.method <;> decide
  simp [path,legs,stop,code,piece,ending,HttpExchange.Listing.branch,
    HttpExchange.Listing.last,neq]

theorem locked {j fmt s t a} (step : Tape.step s j fmt a = some t)
    (room : t.requests.length ≤ 6) : path j s <+: path j t := by
  rcases s with ⟨xs,current⟩
  cases a with
  | signal event =>
    cases event with
    | worker task accepted =>
      cases current with
      | some f => simp [Tape.step] at step
      | none =>
        cases k : request task <;> simp [Tape.step,k] at step <;> subst t
        · exact List.prefix_refl _
        · simp [Tape.requests] at room
          have small : xs.length ≠ 6 := by omega
          rw [stopped]
          by_cases h : xs = []
          · simp [path,legs,h]
          · simp [path,legs,h,small]
    | _ => cases step;exact List.prefix_refl _
  | bindTarget _ _ | receipt _ _ | transmit _ _ =>
    simp [Tape.step,Option.bind_eq_bind,Option.bind_eq_some_iff,active_iff,guard] at step
    obtain ⟨f,⟨rfl,_⟩,_,rfl⟩ := step
    rw [stopped,stopped]
    exact List.prefix_refl _
  | settle i y =>
    simp [Tape.step,Option.bind_eq_bind,Option.bind_eq_some_iff,active_iff,guard] at step
    obtain ⟨f,⟨rfl,_⟩,_,rfl⟩ := step
    rw [stopped]
    simp [path,legs,piece]

theorem pathGrowth {j fmt s t xs}
    (h : HttpExchange.scan j fmt s xs = some t)
    (room : t.requests.length ≤ 6) : path j s <+: path j t := by
  induction xs generalizing s with
  | nil => cases h;exact List.prefix_refl _
  | cons a xs ih =>
    obtain ⟨_,one,tail⟩ := Option.bind_eq_some_iff.mp h
    exact (locked one (Nat.le_trans (irreversible tail).2.1.length_le room)).trans (ih tail)

theorem afterReply {b p g c v r a abort fmt xs ys vs ws n view q u w}
    (ok : certify b p g c v r a abort fmt xs vs ws = some (n,view))
    (ready : prepare p g c = .pass q)
    (held : reserve (a.schedule 0) = .held)
    (later : execution a (subject p g v q abort) fmt (xs ++ ys) = some (u,w)) :
    ∃ more, certify b p g c v r a abort fmt (xs ++ ys) vs (ws ++ more) = some (n,view) := by
  obtain ⟨same,_,t,prep,x,rfl⟩ := HttpExchange.accepts.mp ok
  rw [ready] at prep
  cases prep
  obtain ⟨_,first⟩ := issued x ready held
  obtain ⟨next,safe,_,_⟩ := HttpExchange.detached x ready held later
  obtain ⟨more,eq⟩ := pathGrowth (after first later).2.1 (bounded safe)
  exact ⟨more,HttpExchange.accepts.mpr ⟨same,q,w,ready,next,eq⟩⟩

end HttpExchange.Prefix
