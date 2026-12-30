import ActorBatches.Clients

namespace ActorBatches
open ActorTransfer
open ActorCounter (pack parse_pack)

inductive Receipt where
  | submission (t : Ticket) (event : Event)
  | drained (limit : Nat) (events : List Event) (answer : Answer)
  deriving DecidableEq, Repr

def Receipt.request : Receipt → Call
  | .submission t _ => .post t
  | .drained n .. => .service n

def Receipt.micro : Receipt → List Cmd
  | .submission t _ => [packet t]
  | .drained _ es _ => List.replicate es.length .pump

def Receipt.trace : Receipt → List Event
  | .submission _ e => [e]
  | .drained _ es _ => es

def Receipt.accepted : Receipt → List Ticket
  | .submission t (.accepted _) => [t]
  | _ => []

def Ticket.job (t : Ticket) : Job := ⟨false,t.data.expected,t.data.steps⟩

def turn (s : Service) : Call → Service × Receipt
  | .post t =>
    let (a,e) := next s (packet t)
    (a,.submission t e)
  | .service n =>
    let b := batch s n
    (b.final,.drained n b.events b.reply)

def host (s : Service) : Call → Option (Service × Receipt)
  | .post t => (concrete s (packet t)).map (fun (a,e) => (a,.submission t e))
  | .service n => (loop s 0 [] n).map (fun b => (b.final,.drained n b.events b.reply))

theorem host_step {s} (ok : sound s) (a) : host s a = some (turn s a) := by
  cases a with
  | post => rfl
  | service n => simp [host,evaluated ok,turn]

theorem linearize {s} (ok : sound s) (a) :
    let p := turn s a
    p.2.request = a ∧ run s p.2.micro = (p.1,p.2.trace) ∧ sound p.1 := by
  cases a with
  | post t => exact ⟨rfl,rfl,(after ok (packet t)).1⟩
  | service n =>
    have eq := (batch_exact ok n).combined
    refine ⟨rfl,eq,?_⟩
    have h := (history ok (List.replicate (batch s n).events.length Cmd.pump)).1
    rw [eq] at h
    exact h

theorem post_exact {t} (h : fits (.post t) = true) (s) :
    turn s (.post t) = if s.queue.length < 65536 then
      ({s with queue := s.queue ++ [t.job]},.submission t (.accepted t.job))
    else (s,.submission t .full) := by
  obtain ⟨_,_,x,y⟩ := of_decide_eq_true h
  unfold turn packet send
  by_cases room : s.queue.length < 65536 <;>
    simp [next,offer,decodeJob,parse_pack x y,room,Ticket.job]

/-- A receipt with a full queue consumes the submission index but
    creates no accepted item. No private identity enters the payload. -/
theorem offered {s a} (ok : sound s) (valid : fits a = true) :
    let r := (turn s a).2
    r.micro.all admitted = true ∧
    r.trace.flatMap Event.add = r.accepted.map Ticket.job ∧
    (∀ t ∈ r.accepted, a = .post t) := by
  cases a with
  | post t =>
    have good : admitted (packet t) = true := by
      obtain ⟨_,_,x,y⟩ := of_decide_eq_true valid
      simp [admitted,packet,send,decodeJob,parse_pack x y]
    rw [post_exact valid]
    split <;> simp [Receipt.micro,Receipt.trace,Receipt.accepted,good,Event.add]
  | service n =>
    have add : (batch s n).events.flatMap Event.add = [] := by
      have exactRun := (batch_exact ok n).combined
      have e := batch_exact ok n
      have q := (history ok (List.replicate (batch s n).events.length Cmd.pump)).2.1
      rw [exactRun] at q
      simp only [e.removed,e.pending,List.take_append_drop] at q
      exact List.append_cancel_left (q.trans (List.append_nil _).symm)
    have all (k : Nat) : (List.replicate k Cmd.pump).all admitted = true := by
      induction k <;> simp_all [List.replicate_succ,admitted]
    exact ⟨all _,add,by simp [turn,Receipt.accepted]⟩

end ActorBatches
