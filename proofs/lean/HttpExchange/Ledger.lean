import HttpExchange.Invariant

namespace HttpExchange
open HttpWatch HttpHost
open KeyValue (Bytes)

def Tape.bytes (s : Tape) (f : Flight → Bytes) :=
  s.closed.flatMap (fun p => f p.1) ++ s.live.toList.flatMap f

def sent : Action → Bytes
  | .transmit _ bs => bs
  | _ => []

def seen : Action → Bytes
  | .receipt _ bs => bs
  | _ => []

def issue : Action → Option Request
  | .signal (.worker t _) => request t
  | _ => none

def Ledger (s t : Tape) (xs : List Action) :=
  s.closed <+: t.closed ∧
  t.requests = s.requests ++ xs.filterMap issue ∧
  t.bytes Flight.sent = s.bytes Flight.sent ++ xs.flatMap sent ∧
  t.bytes Flight.observed = s.bytes Flight.observed ++ xs.flatMap seen

theorem account {j fmt s t a} (ok : Tape.step s j fmt a = some t) : Ledger s t [a] := by
  cases a with
  | signal e =>
    cases e with
    | worker task flag =>
      cases l : s.live <;> cases h : request task <;>
        simp [Tape.step,h,l] at ok <;> subst t <;>
        simp [Ledger,Tape.requests,Tape.bytes,h,issue,l,sent,seen]
    | _ => cases ok; simp [Ledger,issue,sent,seen]
  | _ =>
    simp [Tape.step,Option.bind_eq_bind,Option.bind_eq_some_iff,active_iff,guard] at ok
    obtain ⟨f,⟨l,rfl⟩,_,rfl⟩ := ok
    simp [Ledger,Tape.requests,Tape.bytes,issue,l,sent,seen]

theorem ledger {j fmt s t xs} (ok : scan j fmt s xs = some t) : Ledger s t xs := by
  induction xs generalizing s with
  | nil => cases ok; simp [Ledger]
  | cons a xs ih =>
    obtain ⟨u,h,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a₁,a₂,a₃,a₄⟩ := account h
    obtain ⟨b₁,b₂,b₃,b₄⟩ := ih next
    refine ⟨a₁.trans b₁,?_,?_,?_⟩
    · rw [b₂,a₂,show a::xs = [a] ++ xs from rfl,List.filterMap_append,List.append_assoc]
    · simp [b₃,a₃]
    · simp [b₄,a₄]

theorem irreversible {j fmt s t xs} (ok : scan j fmt s xs = some t) :
    s.closed <+: t.closed ∧ s.requests <+: t.requests ∧
    s.bytes Flight.sent <+: t.bytes Flight.sent ∧
    s.bytes Flight.observed <+: t.bytes Flight.observed := by
  obtain ⟨c,r,a,b⟩ := ledger ok
  rw [r,a,b]
  exact ⟨c,List.prefix_append ..,List.prefix_append ..,List.prefix_append ..⟩

def report : Event → Option Request
  | .worker t _ => request t
  | _ => none

theorem requests {j fmt s t xs} (ok : scan j fmt s xs = some t) :
    t.requests = s.requests ++ (xs.filterMap erase).filterMap report := by
  rw [(ledger ok).2.1,List.filterMap_filterMap]
  have h : issue = (fun a => (erase a).bind report) := by
    funext a
    cases a with
    | signal e => cases e <;> rfl
    | _ => rfl
  rw [h]

theorem worker_log {j i s t xs} (ok : replay j i s xs = some t) :
    t.worker.filterMap request = s.worker.filterMap request ++ xs.filterMap report := by
  induction xs generalizing s with
  | nil => cases ok;simp
  | cons a xs ih =>
    obtain ⟨u,h,next⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih next]
    cases a <;> simp [State.advance,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at h
    · obtain ⟨_,_,_,rfl⟩ := h; rfl
    · obtain ⟨_,_,_,rfl⟩ := h
      rename_i task flag _ _ _
      cases r : request task <;> simp [report,r]
    · obtain ⟨_,_,rfl⟩ := h; rfl

end HttpExchange
