import HttpHost.Request

namespace HttpHost

def downgrade (status : Nat) := 301 ≤ status ∧ status ≤ 303

instance (status) : Decidable (downgrade status) := by unfold downgrade; infer_instance

def nextMethod (m : Method) (status : Nat) : Method :=
  if downgrade status then .get else m

def nextBody (q : Request) (status : Nat) :=
  if q.method = .post ∧ downgrade status then [] else q.body

/-- Location is the result of the library's header lookup and to_str.
    Keep the current fields in a retry. This branch requires them empty. -/
def redirect (p : Parser) (g : Grants) (q : Request) (status : Nat)
    (location : Option String) : Decision Request :=
  match location with
  | none => .deny (-502)
  | some text =>
    if q.fields ≠ [] then .deny (-403)
    else
      let m := nextMethod q.method status
      match validate g m (-502) (-403) (p.join q.url.absolute text) with
      | .deny e => .deny e
      | .pass url => .pass ⟨url,m,nextBody q status,q.fields⟩

theorem redirected {p g q s loc r} : redirect p g q s loc = .pass r ↔
    ∃ text, loc = some text ∧ q.fields = [] ∧
      p.join q.url.absolute text = some r.url ∧ Authorized g r.url r.method ∧
      r.method = nextMethod q.method s ∧ r.body = nextBody q s ∧ r.fields = [] := by
  constructor
  · intro h
    simp only [redirect] at h
    (repeat' split at h) <;> try contradiction
    rename_i url eq
    cases h
    obtain ⟨e,ok⟩ := validated.mp eq
    exact ⟨_,rfl,by simp_all,e,ok,rfl,rfl,by simp_all⟩
  · rintro ⟨text,rfl,empty,eq,ok,m,b,f⟩
    rw [m] at ok
    have a := (@validated g _ (-502) (-403) _ _).mpr ⟨eq,ok⟩
    simp only [redirect,empty,ne_eq,not_true_eq_false,if_false,a]
    cases r
    simp_all

theorem no_forward {p g q s} (fields : q.fields ≠ []) (text) :
    redirect p g q s (some text) = .deny (-403) := by simp [redirect,fields]

theorem missing (p g q s) : redirect p g q s none = .deny (-502) := rfl

theorem switch {p g q s l r} (h : redirect p g q s l = .pass r)
    (post : q.method = .post) (d : 301 ≤ s ∧ s ≤ 303) :
    r.method = .get ∧ r.body = [] ∧ Authorized g r.url .get := by
  obtain ⟨_,_,_,_,a,m,b,_⟩ := redirected.mp h
  have hd : downgrade s := d
  simp only [m,nextMethod,if_pos hd] at a
  exact ⟨by simp [m,nextMethod,hd],by simp [b,nextBody,hd,post],a⟩

theorem preserve {p g q s l r} (h : redirect p g q s l = .pass r)
    (d : ¬ downgrade s) :
    r.method = q.method ∧ r.body = q.body ∧ Authorized g r.url q.method := by
  obtain ⟨_,_,_,_,a,m,b,_⟩ := redirected.mp h
  simp only [m,nextMethod,if_neg d] at a
  exact ⟨by simp [m,nextMethod,d],by simp [b,nextBody,d],a⟩

end HttpHost
