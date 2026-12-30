import HttpHost.Contract

namespace HttpHost

/- The route uniqueness, body inheritance and first-response lemmas below
   come from the independent HTTP validation. -/
theorem route_unique {p g v a b i q xs ys}
    (r : Route p g v a i q xs) (s : Route p g v b i q ys) :
    a = b ∧ xs = ys := by
  have ra := required r (Nat.le_max_left xs.length ys.length)
  have rb := required s (Nat.le_max_right xs.length ys.length)
  have h := ra.symm.trans rb
  simp only [Work.mk.injEq,Option.some.injEq,Read.mk.injEq,Decision.pass.injEq] at h
  exact ⟨h.2.2.2,h.1⟩

theorem timely_route_exact {p g v a i q xs}
    (route : Route p g v a i q xs) (size : xs.length ≤ 6) (t) :
    watch t (run p g v 6 i q) = .pass a ↔ xs.length < t := by
  have h := required route size
  rw [observed,h]
  dsimp only
  split <;> simp_all

theorem inherited_post {p g v n i q r}
    (a : r ∈ (run p g v n i q).requests) (post : r.method = .post) :
    q.method = .post ∧ q.body = r.body := by
  induction n generalizing i q with
  | zero => contradiction
  | succ n ih =>
    rw [run] at a
    split at a <;> simp [prepend] at a
    · subst q; exact ⟨post,rfl⟩
    · subst q; exact ⟨post,rfl⟩
    · subst q; exact ⟨post,rfl⟩
    · rcases a with eq|tail
      · subst q; exact ⟨post,rfl⟩
      rename_i next eq
      obtain ⟨m,body⟩ := ih tail
      obtain ⟨s,_,_,_,_,_,ok⟩ := retry.mp eq
      obtain ⟨_,_,_,_,_,stepM,stepB,_⟩ := redirected.mp ok
      simp only [nextMethod] at stepM
      split at stepM
      · rw [m] at stepM; contradiction
      · rename_i same
        simp only [nextBody,same,and_false,if_false] at stepB
        exact ⟨stepM.symm.trans m, stepB.symm.trans body⟩

theorem get_never_posts {p g v n i q} (get : q.method = .get) :
    ∀ r ∈ (run p g v n i q).requests, r.method = .get := by
  intro r mem
  cases h : r.method with
  | get => rfl
  | post =>
    have e := (inherited_post mem h).1
    rw [get] at e; contradiction

theorem every_prefix_post {p g v n i q xs}
    (cut : xs <+: (run p g v n i q).requests) :
    ∀ r ∈ xs, r.method = .post → q.method = .post ∧ q.body = r.body :=
  fun _ mem post => inherited_post (cut.subset mem) post

theorem no_forward_first {p g v n i q s l b}
    (reply : v i q = Reply.response s l b) (lo : 300 ≤ s) (hi : s < 400)
    (headers : q.fields ≠ []) :
    run p g v (n+1) i q = ⟨[q],0,none,some (.deny (if l.isSome then -403 else -502))⟩ := by
  apply refused_redirect reply lo hi
  cases l with
  | none => rfl
  | some x => exact no_forward headers x

/-- A nonempty list of fields at any cut of the secret wrapper
    comes from a single first attempt and one pass over the guest blob. -/
def Origin (t : Suite) :=
  ∀ i ptr len p g v s r out w a,
    invoke (t.image .secret) .secret i ptr len p g v s r = some out →
    out.work = some w → a ∈ w.requests → a.fields ≠ [] →
    w.requests = [a] ∧ Authorized g.net a.url .post ∧ a.method = .post ∧
    FileWrite.copy i.memory FileWrite.bodyCap ⟨ptr+22,2⟩ = .ok a.body ∧
    ∃ raw text expansion, FileWrite.copy i.memory 8192 ⟨ptr+24,len-24⟩ = .ok raw ∧
      utf raw = some text ∧ expand g.secrets text = .pass expansion ∧
      (∀ item ∈ expansion.uses, ∃ bytes left right,
        g.secrets = left ++ (item.1,bytes) :: right ∧ (∀ x ∈ left, x.1 ≠ item.1) ∧
        utf bytes = some item.2) ∧
      parseFields (expansion.text.splitOn "\n") = .pass a.fields

theorem origin {t} (ok : check t = true) : Origin t := by
  intro i ptr len p g v s r out w a inv work mem fields
  rw [exact_result ok] at inv
  cases inv
  obtain ⟨_,q,prep,rfl⟩ := worker.mp work
  have first : a = q := by
    have tail := empty_tail p g.net v 6 0 q
    rw [run] at mem tail
    split at mem <;> simp [prepend] at mem tail
    · exact mem
    · exact mem
    · exact mem
    · rename_i next eq
      rw [eq] at tail
      exact mem.resolve_right (fun h => fields (tail a h))
  subst a
  have auth := (granted prep).1
  have m : q.method = .post := (prepared.mp prep).2.1
  rw [m] at auth
  simp only [call,show (Kind.secret == .secret) = true from rfl] at prep
  obtain ⟨body,raw,text,expansion,copy,dec,scan,used,parse⟩ := secret_request prep
  refine ⟨single fields _ _ _ 5 _,auth,m,body,raw,text,expansion,copy,dec,scan,?_,parse⟩
  intro item usedHere
  obtain ⟨bytes,select,value⟩ := used item usedHere
  obtain ⟨l,r,eq,earlier⟩ := first_granted select
  exact ⟨bytes,l,r,eq,earlier,value⟩

theorem direct (p g q) (bs : KeyValue.Bytes) (size : bs.length ≤ KeyValue.valueCap) :
    let v : Peer := fun _ _ => .response 200 none ⟨bs,.eof⟩
    Route p g v bs 0 q [q] ∧ watch 2 (run p g v 6 0 q) = .pass bs ∧
      watch 1 (run p g v 6 0 q) = .deny (-502) := by
  intro v
  have h : Route p g v bs 0 q [q] := .last rfl (by simp) size
  refine ⟨h,(timely_route_exact h (by simp) 2).mpr (by simp),?_⟩
  apply timeout
  rw [required h (by simp)]
  exact Nat.le_refl 1

end HttpHost
