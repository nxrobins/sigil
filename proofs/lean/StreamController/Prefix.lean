import StreamController.Progress
namespace StreamController
open StreamLine StreamBudget

/-- A failed attempt leaves no ghost commit. Re-running the consumed
    commands reproduces the same state, calls and irreversible bytes. -/
theorem used (g p f m cs) :
    let r := play g p f m cs
    cs = cs.take r.events.length ++ r.unused ∧
    play g p f m (cs.take r.events.length) = {r with unused := []} := by
  induction cs generalizing f m with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases j : act g p f m c with
    | none => simp [play,j]
    | some next =>
      obtain ⟨x,u,ls⟩ := next
      obtain ⟨len,eq⟩ := ih u (change m x)
      simp only [play,j,Run.prepend,List.length_cons,List.take_succ_cons,
        List.cons_append,List.cons.injEq,eq]
      exact ⟨⟨trivial,len⟩,trivial⟩

theorem halted (g p f m cs) :
    let r := play g p f m cs
    ∀ c tail, r.unused = c::tail → act g p r.frame r.memory c = none := by
  induction cs generalizing f m with
  | nil => intro r c tail bad;contradiction
  | cons c cs ih =>
    cases a : act g p f m c with
    | none => simp [play,a]
    | some next =>
      obtain ⟨x,u,ls⟩ := next
      simpa only [play,a,Run.prepend] using ih u (change m x)

theorem fixed (g p f m cs more) :
    let r := play g p f m cs
    r.unused ≠ [] → play g p f m (cs ++ more) = { r with unused := r.unused ++ more } := by
  induction cs generalizing f m with
  | nil => intro r bad;exact False.elim (bad rfl)
  | cons c cs ih =>
    cases a : act g p f m c with
    | none => simp [play,a]
    | some next =>
      obtain ⟨x,u,ls⟩ := next
      simp only [List.cons_append,play,a,Run.prepend]
      intro bad
      rw [ih u (change m x) bad]

variable {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes}
  {o : Observation} {cs : List Pulse}

theorem consumed (run : drive i e p b source cs = some o) :
    cs = cs.take o.record.report.log.events.length ++ o.unused ∧
    certify i e p b source (cs.take o.record.report.log.events.length)
      {o with unused := []} = true := by
  obtain ⟨h,word,rfl⟩ := driven run
  have ⟨eq,same⟩ := used (invoke i e) p (beginRun p,.active b) {rest:=source} cs
  refine ⟨eq,certified.mpr ⟨?_,rfl⟩⟩
  change drive i e p b source (cs.take (start i e p b source cs).events.length) = _
  simp only [drive,h,word,and_self,if_true,start,same]
  rfl

theorem first_refusal (run : drive i e p b source cs = some o)
    (bad : o.unused ≠ []) (more) :
    drive i e p b source (cs ++ more) = some {o with unused := o.unused ++ more} ∧
    ∀ alt, certify i e p b source (cs ++ more) alt = false := by
  obtain ⟨h,word,rfl⟩ := driven run
  have stay := fixed (invoke i e) p (beginRun p,.active b) {rest:=source} cs more bad
  constructor
  · simp only [drive,h,word,and_self,if_true,start,stay];rfl
  · intro alt
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨run,all⟩ := certified.mp yes
    simp only [drive,h,word,and_self,if_true,start,stay,Option.some.injEq] at run
    subst alt
    exact bad (List.append_eq_nil_iff.mp all).1

end StreamController
