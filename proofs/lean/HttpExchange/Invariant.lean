import HttpExchange.Wire

namespace HttpExchange
open HttpWatch HttpHost

def Flight.Valid (j : Job) (fmt : Format) (f : Flight) :=
  f.observed <+: f.sent ∧ f.sent <+: fmt f.index f.intended ∧
  (f.endpoint = none → f.sent = []) ∧
  ∀ a, f.endpoint = some a → a = f.intended ∧ j.parser.parse a.url.absolute = some a.url

def Tape.Valid (s : Tape) (j : Job) (fmt : Format) :=
  (∀ k f y, s.closed[k]? = some (f,y) →
    f.index = k ∧ f.Valid j fmt ∧ lastAllowed j f y ∧ y = j.peer k f.intended) ∧
  ∀ f, s.live = some f → f.index = s.closed.length ∧ f.Valid j fmt

theorem initial (j fmt) : Tape.Valid {} j fmt := by simp [Tape.Valid]

theorem extend {j fmt s f y}
    (v : Tape.Valid s j fmt) (here : s.live = some f)
    (stop : lastAllowed j f y) (reply : y = j.peer f.index f.intended) :
    Tape.Valid ⟨s.closed ++ [(f,y)],none⟩ j fmt := by
  constructor
  · intro k g z h
    obtain ⟨idx,safe⟩ := v.2 f here
    by_cases lt : k < s.closed.length
    · rw [List.getElem?_append_left lt] at h
      exact v.1 _ _ _ h
    · rw [List.getElem?_append_right (by omega)] at h
      cases diff : k - s.closed.length with
      | zero =>
        rw [diff] at h
        cases h
        have eq : f.index = k := by omega
        exact ⟨eq,safe,stop,by rw [← eq]; exact reply⟩
      | succ n => simp [diff] at h
  · simp

theorem worker_ok {j fmt s t task sent}
    (v : Tape.Valid s j fmt) (ok : s.step j fmt (.signal (.worker task sent)) = some t) :
    t.Valid j fmt := by
  simp only [Tape.step] at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
    exact ⟨v.1,by simp [Flight.Valid]⟩
  · cases ok; exact v

theorem keep {j fmt s t a}
    (v : Tape.Valid s j fmt) (ok : s.step j fmt a = some t) :
    t.Valid j fmt := by
  cases a with
  | signal e =>
    cases e with
    | worker t sent => exact worker_ok v ok
    | _ => cases ok; exact v
  | bindTarget i actual =>
    simp only [Tape.step,Option.bind_eq_bind,Option.bind_eq_some_iff,active_iff,guard] at ok
    simp at ok
    obtain ⟨f,⟨here,rfl⟩,⟨_,rfl,parse⟩,rfl⟩ := ok
    obtain ⟨idx,a,b,_⟩ := v.2 f here
    refine ⟨v.1,?_⟩
    intro f' h; cases h
    exact ⟨idx,a,b,by simp,by simp [parse]⟩
  | transmit i bs =>
    simp [Tape.step,Option.bind_eq_bind,Option.bind_eq_some_iff,active_iff,guard] at ok
    obtain ⟨f,⟨here,rfl⟩,⟨openEnd,_,sub⟩,rfl⟩ := ok
    obtain ⟨idx,a,_,_,p⟩ := v.2 f here
    refine ⟨v.1,?_⟩
    intro f' h; cases h
    exact ⟨idx,a.trans (List.prefix_append ..),sub,fun h => by change f.endpoint = none at h; simp [h] at openEnd,p⟩
  | receipt i bs =>
    simp [Tape.step,Option.bind_eq_bind,Option.bind_eq_some_iff,active_iff,guard] at ok
    obtain ⟨f,⟨here,rfl⟩,⟨_,sub⟩,rfl⟩ := ok
    obtain ⟨idx,_,b,c,p⟩ := v.2 f here
    refine ⟨v.1,?_⟩
    intro f' h; cases h
    exact ⟨idx,sub,b,c,p⟩
  | settle i y =>
    simp [Tape.step,Option.bind_eq_bind,Option.bind_eq_some_iff,active_iff,guard] at ok
    obtain ⟨f,⟨here,rfl⟩,⟨stop,reply⟩,rfl⟩ := ok
    exact extend v here stop reply

theorem preserved {j fmt s t xs} (v : Tape.Valid s j fmt)
    (ok : scan j fmt s xs = some t) : t.Valid j fmt := by
  induction xs generalizing s with
  | nil => cases ok;exact v
  | cons a xs ih =>
    obtain ⟨m,h,next⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (keep v h) next

end HttpExchange
