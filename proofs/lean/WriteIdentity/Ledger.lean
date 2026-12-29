import WriteIdentity.Transfer

namespace WriteIdentity
open FileWrite

/-- Payload state is keyed solely by lifetime. An open commits an
    empty file, while later positive replies append to that lifetime. -/
def change (s : Store) : Entry → Store
  | .truncate o => put s o.key []
  | .io (.commit o xs) => put s o.key ((s o.key).getD [] ++ xs)
  | _ => s

def ledger (s : Store) (j : Journal) := j.foldl change s

theorem prefix_metadata (s : Store) (ms : List Mediation) (j) :
    ledger s (ms.map Entry.mediate ++ j) = ledger s j := by
  induction ms with
  | nil => rfl
  | cons x xs ih => exact ih

theorem append_bytes {o u v es} (runs : run o u es = some v) (s xs) :
    ledger (put s o.key xs) (es.map Entry.io) = put s o.key (xs ++ writes es) := by
  induction es generalizing u xs with
  | nil => simp [ledger,writes]
  | cons e es ih =>
    rw [run,Option.bind_eq_some_iff] at runs
    obtain ⟨state,one,rest⟩ := runs
    change ledger (change (put s o.key xs) (.io e)) (es.map Entry.io) = _
    cases e with
    | commit id ys =>
      have same : id = o := by
        cases u <;> simp only [step] at one <;> try contradiction
        split at one <;> try contradiction
        exact (by assumption : id = o ∧ ys ≠ [] ∧ _).1
      subst id
      have add : change (put s o.key xs) (.io (.commit o ys)) = put s o.key (xs ++ ys) := by
        funext k; by_cases k = o.key <;> simp_all only [change,put,if_true,Option.getD_some,if_false]
      rw [add,ih rest,writes,List.append_assoc]
    | _ => exact ih rest xs

def fragment (s : String) (d : Destination) (es : List Event) : Journal :=
  (preamble s d).map Entry.mediate ++ .truncate d.obj :: es.map Entry.io

theorem account {d : Destination} {xs es state}
    (runs : run d.obj (next xs) es = some state) (files s) :
    ledger files (fragment s d es) = put files d.key (writes es) := by
  rw [fragment,prefix_metadata]
  exact append_bytes runs files []

variable {f : System} {j : Job} {d : Destination} {h : Handle}
  {s wire k} {xs : Bytes} {ts : List Turn} {es : List Event}

theorem state_at (ok : Verified f j d (.opened h) s wire k)
    (cut : es <+: (serve d.obj xs ts).events) :
    let saved := ledger f.files (fragment s d es)
    (∃ q, run d.obj (next xs) es = some q ∧ Account xs (writes es) q) ∧
    writes es <+: xs ∧ saved h.key = some (writes es) ∧
    (∀ other, other ≠ h.key → saved other = f.files other) ∧
    project f.names saved = observed (project f.names f.files) (fragment s d es) ∧
    (∀ p t, ReadProvider.follow (created f d) f.root p = some t → p ≠ d.path →
      saved t.key = f.files t.key) := by
  have hold := (opened ok).1
  obtain ⟨q,runs,acc,sub,part⟩ := FileWrite.cut (conforms d.obj xs ts) cut
  dsimp only
  rw [account runs]
  refine ⟨⟨q,runs,acc⟩,sub.trans part,?_,?_,?_,?_⟩
  · simp [put,hold.key]
  · intro other ne; rw [hold.key] at ne; exact if_neg ne
  · change project f.names (put f.files d.obj.key (writes es)) = _
    rw [replaced (o:=d.obj) hold.label,fragment,post runs]
  · intro p t hit diff
    have ne := mt (no_alias ok.loc hold hit) diff
    rw [hold.key] at ne
    exact if_neg ne

/-- Covers cuts before open, the instant of creation or truncation,
    pending calls, successful writes, failures and closing. -/
theorem every_prefix (ok : Verified f j d (.opened h) s wire k)
    (cap : xs.length ≤ bodyCap) {a}
    (sub : a <+: journal j (.found d (.opened h)) xs ts) :
    (a <+: (preamble s d).map Entry.mediate ∧ ledger f.files a = f.files) ∨
      ∃ events, events <+: (serve d.obj xs ts).events ∧ a = fragment s d events ∧
        ledger f.files a = put f.files h.key (writes events) ∧ writes events <+: xs := by
  rw [after_open ok cap] at sub
  have quiet {p} (early : p <+: (preamble s d).map Entry.mediate) :
      ledger f.files p = f.files := by
    obtain ⟨ms,rfl,_⟩ := map_cut early
    simpa [ledger] using prefix_metadata f.files ms []
  rcases prefix_split sub with pre | ⟨rest,rfl,part⟩
  · exact .inl ⟨pre,quiet pre⟩
  rw [List.prefix_cons_iff] at part
  rcases part with rfl | ⟨tail,rfl,later⟩
  · rw [List.append_nil]; exact .inl ⟨List.prefix_refl _,quiet (List.prefix_refl _)⟩
  obtain ⟨events,rfl,cut⟩ := map_cut later
  obtain ⟨q,runs,_,a,b⟩ := FileWrite.cut (conforms d.obj xs ts) cut
  exact .inr ⟨events,cut,rfl,by rw [(opened ok).1.key]; exact account runs _ _,a.trans b⟩

end WriteIdentity
