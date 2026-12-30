import StreamController.Commands
namespace StreamController
open StreamLine StreamBudget

variable {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes}
  {q : Quota} {m : Memory} {es : List Event} {f : Online.Frame}
  {s : State} {l : Log} {r : Record} {o : Observation} {cs : List Pulse}

theorem follow (h : checked i = true) (a : Granted p) (fits : Realizes q p m es)
    (ok : Online.collect p (invoke i e) f es = some (s,l)) (more : List Pulse) :
    es <+: (play (invoke i e) p f m (es.map (encode q) ++ more)).events := by
  induction es generalizing m f l s with
  | nil => exact List.nil_prefix
  | cons x es ih =>
    rw [Online.collect] at ok
    cases j : Online.feed p (invoke i e) f x with
    | none => rw [j] at ok; contradiction
    | some pair =>
      obtain ⟨u,ls⟩ := pair
      have action := (acted (m:=m) (c:=encode q x) h).mpr
        ⟨a,selected (Online.protocol _ j) fits.1,j⟩
      rw [j] at ok
      cases k : Online.collect p (invoke i e) u es with
      | none => simp [k] at ok
      | some pair =>
        obtain ⟨t,z⟩ := pair
        simp only [List.map_cons,List.cons_append,play,action,Run.prepend]
        exact List.cons_prefix_cons.mpr ⟨rfl,ih fits.2 k⟩

theorem predict_prefix (a : Granted p) (fits : Realizes q p {rest:=source} es)
    (ok : check i e p b es r = true) (part : es.map (encode q) <+: cs)
    (out : drive i e p b source cs = some o) :
    es <+: o.record.report.log.events := by
  obtain ⟨more,rfl⟩ := part
  obtain ⟨h,word,rfl⟩ := driven out
  have obs := Online.agrees.mpr ok
  cases k : Online.collect p (invoke i e) (beginRun p,.active b) es with
  | none => simp [Online.observe,h,word,guard,k] at obs
  | some pair =>
    obtain ⟨s,l⟩ := pair
    exact follow h a fits k more

theorem realize (a : Granted p) (fits : Realizes q p {rest:=source} es)
    (ok : check i e p b es r = true) :
    ∃ o, certify i e p b source (es.map (encode q)) o = true ∧ o.record = r := by
  obtain ⟨h,word,_⟩ := accepted.mp (bound.mp ok).2
  have out : ∃ o, drive i e p b source (es.map (encode q)) = some o :=
    by simp [drive,h,word]
  obtain ⟨o,run⟩ := out
  have part := predict_prefix a fits ok (List.prefix_refl _) run
  have length := (effects run).2.2
  rw [List.length_map] at length
  have lim := part.length_le
  have zero : o.unused = [] := List.eq_nil_of_length_eq_zero (by omega)
  have same : es = o.record.report.log.events := part.eq_of_length (by omega)
  have main := checked_record run
  rw [←same] at main
  exact ⟨_,certified.mpr ⟨run,zero⟩,StreamBudget.unique main ok⟩

theorem complete (phys : Faithful {rest:=source} es) (ok : check i e p b es r = true) :
    ∃ o, certify i e p b source (es.map (encode minimal)) o = true ∧ o.record = r := by
  by_cases a : Granted p
  · exact realize a (canonical phys p) ok
  obtain ⟨h,word,_,s,trace,_⟩ := accepted.mp (bound.mp ok).2
  cases es with
  | nil =>
    have run := denied h word a e source []
    exact ⟨_,certified.mpr ⟨run,rfl⟩,StreamBudget.unique (checked_record run) ok⟩
  | cons x xs => rw [(no_grants a).2] at trace;contradiction

theorem characterization :
    (∃ cmds o, certify i e p b source cmds o = true ∧ o.record = r) ↔
    Faithful {rest:=source} r.report.log.events ∧
      check i e p b r.report.log.events r = true := by
  constructor
  · rintro ⟨cmds,o,valid,rfl⟩
    have run := (certified.mp valid).1
    exact ⟨(effects run).1,checked_record run⟩
  · rintro ⟨phys,ok⟩;exact ⟨_,complete phys ok⟩

end StreamController
