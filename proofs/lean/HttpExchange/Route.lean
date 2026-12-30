import HttpExchange.Ledger

namespace HttpExchange
open HttpWatch HttpHost

/-- Each retry follows the preceding response, even when both URLs
    coincide. The counter distinguishes repeated application requests. -/
def Link (p : Parser) (g : Grants) (y : Reply) (q r : Request) :=
  ∃ status text body,
    y = .response status (some text) body ∧ 300 ≤ status ∧ status < 400 ∧
    q.fields = [] ∧ p.join q.url.absolute text = some r.url ∧
    Authorized g r.url r.method ∧ r.method = nextMethod q.method status ∧
    r.body = nextBody q status ∧ r.fields = []

theorem link_iff {p g y q r} : Link p g y q r ↔ step p g q y = .follow r := by
  rw [retry]
  constructor
  · rintro ⟨s,t,b,resp,lo,hi,h⟩
    exact ⟨s,some t,b,resp,lo,hi,redirected.mpr ⟨t,rfl,h⟩⟩
  · rintro ⟨s,l,b,resp,lo,hi,h⟩
    obtain ⟨t,rfl,rest⟩ := redirected.mp h
    exact ⟨s,t,b,resp,lo,hi,rest⟩

theorem head (p g v n i q) : (run p g v (n+1) i q).requests[0]? = some q := by
  rw [run]; split <;> rfl

theorem adjacent {p g v n i q k a b}
    (first : (run p g v n i q).requests[k]? = some a)
    (second : (run p g v n i q).requests[k+1]? = some b) :
    Link p g (v (i+k) a) a b := by
  induction n generalizing i q k with
  | zero => contradiction
  | succ n ih =>
    rw [run] at first second
    split at second <;> simp [prepend] at second
    rename_i r h
    rw [h] at first
    cases k with
    | zero =>
      cases first
      cases n with
      | zero => contradiction
      | succ m =>
        rw [head] at second
        cases second
        exact link_iff.mpr h
    | succ k =>
      rw [show i+k.succ = i+1+k from by omega]
      exact ih first second

theorem get_body {p g v n i q a} (clean : q.method = .get → q.body = [])
    (mem : a ∈ (run p g v n i q).requests) (get : a.method = .get) : a.body = [] := by
  induction n generalizing i q with
  | zero => contradiction
  | succ n ih =>
    rw [run] at mem
    split at mem <;> simp [prepend] at mem
    · exact mem.symm ▸ clean (by rwa [← mem])
    · exact mem.symm ▸ clean (by rwa [← mem])
    · exact mem.symm ▸ clean (by rwa [← mem])
    rcases mem with rfl|tail
    · exact clean get
    apply ih _ tail
    rename_i r h
    obtain ⟨s,_,_,_,_,_,_,_,_,method,body,_⟩ := link_iff.mpr h
    rw [body,method]
    cases e : q.method <;> simp [nextBody,nextMethod,e] <;> grind

theorem prepared_body {p g c q} (ready : prepare p g c = .pass q)
    (get : q.method = .get) : q.body = [] := by
  obtain ⟨_,m,pay⟩ := prepared.mp ready
  rw [m] at get
  cases h : c.data <;> simp [h,Data.method,payload] at get pay
  exact pay.1

def AtUse (j : Job) (q : Request) :=
  (q.url.scheme = "http" ∨ q.url.scheme = "https") ∧
  (∃ h entry, q.url.host = some h ∧ entry ∈ j.grants ∧
    q.method ∈ entry.2 ∧ matchesHost entry.1 h.toLower = true) ∧
  (q.method = .post → j.initial.method = .post ∧ j.initial.body = q.body) ∧
  (q.method = .get → q.body = []) ∧
  (q.fields ≠ [] → j.work.requests = [q])

theorem at_use {p g c q v abort a}
    (ready : prepare p g c = .pass q)
    (mem : a ∈ (subject p g v q abort).work.requests) :
    AtUse (subject p g v q abort) a := by
  obtain ⟨scheme,h,host,ok⟩ := safe (granted ready).1 a mem
  obtain ⟨entry,m,method,pattern⟩ := same_grant.mp ok
  refine ⟨scheme,⟨h,entry,host,m,method,pattern⟩,inherited_post mem,
    get_body (prepared_body ready) mem,?_⟩
  intro fields
  have eq : a = q := by
    change a ∈ (run p g.net v (5+1) 0 q).requests at mem
    have tail := empty_tail p g.net v 6 0 q
    rw [run] at mem tail
    split at mem <;> simp [prepend] at mem
    · exact mem
    · exact mem
    · exact mem
    rename_i r h
    rw [h] at tail
    exact mem.resolve_right (fun t => fields (tail a t))
  subst a
  exact single fields ..

end HttpExchange
