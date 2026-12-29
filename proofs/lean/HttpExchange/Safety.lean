import HttpExchange.Route

namespace HttpExchange
open HttpWatch HttpHost

def Tape.member (s : Tape) (f : Flight) :=
  s.live = some f ∨ ∃ k : Nat, ∃ y, s.closed[k]? = some (f,y)

theorem position {j fmt s f} (safe : Tape.Valid s j fmt) (member : s.member f) :
    f.Valid j fmt ∧ s.requests[f.index]? = some f.intended := by
  rcases member with h | ⟨i,y,h⟩
  · obtain ⟨index,ok⟩ := safe.2 _ h
    exact ⟨ok,by simp [Tape.requests,h,index]⟩
  · obtain ⟨index,ok,_⟩ := safe.1 _ _ _ h
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    refine ⟨ok,?_⟩
    rw [index,Tape.requests,List.getElem?_append_left (by simpa using lt)]
    simp [h]

theorem earlier {s : Tape} {i b} (h : s.requests[i+1]? = some b) :
    ∃ f y, s.closed[i]? = some (f,y) := by
  have len := (List.getElem?_eq_some_iff.mp h).choose
  simp only [Tape.requests,List.length_append,List.length_map] at len
  have lt : i < s.closed.length := by
    cases q : s.live <;> simp [q] at len <;> omega
  exact ⟨s.closed[i].1,s.closed[i].2,by simp [lt]⟩

theorem take_index {α : Type} {xs ys : List α} {i : Nat} {v}
    (sub : xs <+: ys) (h : xs[i]? = some v) : ys[i]? = some v := by
  obtain ⟨rest,rfl⟩ := sub
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

def Tape.Safe (s : Tape) (j : Job) (fmt : Format) :=
  s.Valid j fmt ∧ s.requests <+: j.work.requests

theorem destination {p g c q v abort fmt s f u}
    (ready : prepare p g c = .pass q)
    (safe : Tape.Safe s (subject p g v q abort) fmt)
    (member : s.member f) (bound : f.endpoint = some u) :
    u = f.intended ∧ p.parse u.url.absolute = some u.url ∧
    AtUse (subject p g v q abort) u ∧ f.observed <+: f.sent ∧ f.sent <+: fmt f.index u := by
  obtain ⟨ok,idx⟩ := position safe.1 member
  obtain ⟨rfl,parse⟩ := ok.2.2.2 _ bound
  have mem := List.mem_of_getElem? (take_index safe.2 idx)
  exact ⟨rfl,parse,at_use ready mem,ok.1,ok.2.1⟩

theorem transmission {j fmt s f} (safe : Tape.Safe s j fmt)
    (member : s.member f) (data : f.sent ≠ [] ∨ f.observed ≠ []) :
    f.endpoint = some f.intended := by
  have ok := (position safe.1 member).1
  cases h : f.endpoint with
  | some u => rw [(ok.2.2.2 _ h).1]
  | none =>
    have zero := ok.2.2.1 h
    have sub := ok.1
    simp [zero] at sub
    simp [zero,sub] at data

theorem first {j fmt s q} (safe : Tape.Safe s j fmt) (h : s.requests[0]? = some q) :
    q = j.initial := by
  have k := take_index safe.2 h
  rw [Job.work,head] at k
  exact (Option.some.inj k).symm

theorem previous {j fmt s i b} (safe : Tape.Safe s j fmt)
    (h : s.requests[i+1]? = some b) :
    ∃ f y, s.closed[i]? = some (f,y) ∧ f.index = i ∧
      f.endpoint = some f.intended ∧ y = j.peer i f.intended ∧
      Link j.parser j.grants y f.intended b := by
  obtain ⟨f,y,here⟩ := earlier h
  obtain ⟨idx,ok,terminal,reply⟩ := safe.1.1 _ _ _ here
  have a := (position (f:=f) safe.1 (Or.inr ⟨i,y,here⟩)).2
  rw [idx] at a
  have h₁ := take_index safe.2 a
  have h₂ := take_index safe.2 h
  have link : Link j.parser j.grants y f.intended b := by
    rw [reply]
    simpa using adjacent (i:=0) (v:=j.peer) (g:=j.grants) (p:=j.parser) (n:=6)
      (q:=j.initial) h₁ h₂
  refine ⟨f,y,here,idx,?_,reply,link⟩
  obtain ⟨_,_,_,rfl,_⟩ := link
  cases h : f.endpoint with
  | none => simp [lastAllowed,h] at terminal
  | some u => rw [(ok.2.2.2 _ h).1]

theorem bounded {j fmt s} (safe : Tape.Safe s j fmt) : s.requests.length ≤ 6 :=
  Nat.le_trans safe.2.length_le (budget ..).2

end HttpExchange
