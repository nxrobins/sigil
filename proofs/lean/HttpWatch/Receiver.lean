import HttpWatch.Sender

namespace HttpWatch
open HttpHost

inductive Stop where
  | timeout | disconnected | done (a : Answer)
  deriving Repr, DecidableEq

inductive Rx where
  | starting
  | waiting (hops : Nat)
  | stopped (hops : Nat) (reason : Stop)
  | closed (hops : Nat) (reason : Stop)
  deriving Repr, DecidableEq

inductive Input where
  | dropTx
  | take (m : Message)
  | expire
  | disconnect
  | dropRx
  deriving Repr, DecidableEq

def Rx.hops : Rx → Nat
  | .starting => 0
  | .waiting n | .stopped n _ | .closed n _ => n

def Rx.reason : Rx → Option Stop
  | .starting | .waiting _ => none
  | .stopped _ s | .closed _ s => some s

def Rx.reply : Rx → Option Answer
  | .closed _ (.done a) => some a
  | .closed _ _ => some (.deny (-502))
  | _ => none

def Rx.consumed (r : Rx) :=
  List.replicate r.hops Message.hop ++
    match r.reason with
    | some (.done a) => [.done a]
    | _ => []

def Rx.take (r : Rx) (posts : List Message) (gone : Bool) (a : Input) : Option Rx :=
  match r,a with
  | .starting,.dropTx => some (.waiting 0)
  | .waiting n,.take m =>
    if n < 7 ∧ posts[n]? = some m then
      match m with
      | .hop => some (.waiting (n+1))
      | .done x => some (.stopped n (.done x))
    else none
  | .waiting n,.expire =>
    if n < 7 ∧ posts.length = n ∧ !gone then some (.stopped n .timeout) else none
  | .waiting n,.disconnect =>
    if n < 7 ∧ posts.length = n ∧ gone then some (.stopped n .disconnected) else none
  | .stopped n s,.dropRx => some (.closed n s)
  | _,_ => none

theorem fifo {r s posts gone a} (good : Rx.consumed r <+: posts)
    (ok : r.take posts gone a = some s) : s.consumed <+: posts := by
  cases r <;> cases a <;> simp only [Rx.take] at ok <;> try contradiction
  · cases ok; exact good
  · rename_i n m
    split at ok
    · rename_i h
      have eq : posts.take n = List.replicate n Message.hop := by
        obtain ⟨xs,eq⟩ := good
        simp [Rx.consumed,Rx.hops,Rx.reason] at eq
        rw [← eq]
        simp
      have sub := List.take_prefix (n+1) posts
      rw [List.take_add_one,eq,h.2] at sub
      cases m <;> cases ok <;>
        simpa [Rx.consumed,Rx.hops,Rx.reason,List.replicate_succ'] using sub
    · contradiction
  · split at ok <;> cases ok; exact good
  · split at ok <;> cases ok; exact good
  · cases ok; exact good

theorem stable {r s posts gone a answer}
    (closed : Rx.reply r = some answer) (ok : r.take posts gone a = some s) : False := by
  cases r <;> simp [Rx.reply] at closed
  cases a <;> contradiction

theorem no_more {r s posts gone a} (stop : Rx.reason r ≠ none)
    (ok : r.take posts gone a = some s) :
    a = .dropRx ∧ s.reason = r.reason ∧ s.consumed = r.consumed := by
  cases r <;> simp [Rx.reason] at stop
  all_goals cases a <;> try contradiction
  cases ok
  exact ⟨rfl,rfl,rfl⟩

theorem hops_bound {n : Nat} {w : Work} (part : List.replicate n Message.hop <+: mail w) :
    n ≤ w.beats := by
  by_cases h : w.beats < n
  case neg => omega
  obtain ⟨xs,eq⟩ := part
  have e := congrArg (fun xs => xs[w.beats]?) eq
  simp [mail,h,List.getElem?_append_right,List.getElem?_append_left] at e
  cases h' : w.done <;> simp [h'] at e

theorem final_message {n a w}
    (part : List.replicate n Message.hop ++ [.done a] <+: mail w) :
    n = w.beats ∧ w.done = some a := by
  have le := hops_bound ((List.prefix_append ..).trans part)
  obtain ⟨xs,eq⟩ := part
  have e := congrArg (fun (l : List Message) => l[n]?) eq
  simp only [List.append_assoc] at e
  rw [List.getElem?_append_right (by simp)] at e
  simp at e
  by_cases h : n < w.beats
  · simp [mail,List.getElem?_append_left (show n < (List.replicate w.beats Message.hop).length by simpa),h] at e
  have he : n = w.beats := by omega
  subst n
  cases h' : w.done <;> simp_all [mail]

theorem windows {r w} (part : Rx.consumed r <+: mail w) (bound : w.beats ≤ 6) :
    r.hops ≤ 6 ∧ r.consumed.length ≤ 7 := by
  have le := hops_bound ((List.prefix_append ..).trans part)
  have n := part.length_le
  cases h : w.done <;> simp [mail,h] at n <;> omega

theorem agrees {r w a} (part : Rx.consumed r <+: mail w) (bound : w.beats ≤ 6)
    (ok : r.reply = some a) : watch r.consumed.length w = a := by
  cases r <;> try contradiction
  rename_i n reason
  cases reason with
  | done b =>
    have t := final_message (n:=n) part
    simp [Rx.reply] at ok
    simp [watch,HttpHost.windows,Rx.consumed,Rx.hops,Rx.reason,t.1,t.2,show w.beats < 7 by omega,ok]
  | _ =>
    simp [Rx.reply] at ok
    have t := hops_bound (n:=n) (w:=w) (by simpa [Rx.consumed,Rx.hops,Rx.reason] using part)
    simpa [Rx.consumed,Rx.hops,Rx.reason,ok] using timeout t

end HttpWatch
