import ActorTransfer.Service

namespace ActorTransfer
open ActorCounter

def offer (s : Service) (d h : Nat) (bs : Bytes) : Service × Event :=
  match decodeJob d h bs with
  | none => (s,.invalid)
  | some j =>
    if s.queue.length < 65536 then ({s with queue := s.queue ++ [j]},.accepted j)
    else (s,.full)

def next (s : Service) : Cmd → Service × Event
  | .submit d h bs => offer s d h bs
  | .pump =>
    match s.queue with
    | [] => (s,.idle)
    | j::js => deliver {s with queue := js} j

def concrete (s : Service) : Cmd → Option (Service × Event)
  | .submit d h bs => some (offer s d h bs)
  | .pump =>
    match s.queue with
    | [] => some (s,.idle)
    | j::js => supervise {s with queue := js} j

variable {s t : Service} {e : Event} {a : Cmd}

theorem shorter (ok : sound s) {j js} (h : s.queue = j::js) :
    sound {s with queue := js} := by
  unfold sound at *
  simp [h] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,by
    simp only
    have l := ok.2.2.2.2.2.1
    omega,ok.2.2.2.2.2.2.2⟩

theorem simulation (ok : sound s) (a) : concrete s a = some (next s a) := by
  cases a with
  | submit => rfl
  | pump =>
    cases h : s.queue with
    | nil => simp [concrete,next,h]
    | cons j js => simp [concrete,next,h,implemented (shorter ok h)]

theorem deliver_ok (ok : sound s) (j) :
    sound (deliver s j).1 ∧ (deliver s j).1.queue = s.queue ∧
    (deliver s j).1.restarts = s.restarts + (deliver s j).2.reset ∧
    (deliver s j).2.remove = [j] ∧ (deliver s j).2.add = [] := by
  obtain ⟨l,p,b,f,r,q⟩ := ok
  have bounds := charge_bound j.expected j.steps _ 5 b
  unfold deliver settle
  split
  · next h =>
    have small := (Bool.and_eq_true _ _ |>.mp h).2
    exact ⟨⟨l,p,show 0 < modulus by decide,show 5 ≤ 5 by decide,of_decide_eq_true small,q⟩,rfl,rfl,rfl,rfl⟩
  exact ⟨⟨l,p,bounds.1,bounds.2.1,r,q⟩,rfl,rfl,rfl,rfl⟩

def Preserves (s t : Service) (e : Event) :=
  sound t ∧ s.queue ++ e.add = e.remove ++ t.queue ∧ t.restarts = s.restarts + e.reset

theorem preserve (ok : sound s) (step : next s a = (t,e)) : Preserves s t e := by
  cases a with
  | submit d h bs =>
    simp only [next,offer] at step
    cases get : decodeJob d h bs with
    | none =>
      rw [get] at step
      cases step
      simp [Preserves,ok,Event.add,Event.remove,Event.reset]
    | some j =>
      rw [get] at step
      simp only at step
      split at step
      · next room =>
        cases step
        have w := (wellformed get).2.2.2
        have bound : sound {s with queue := s.queue ++ [j]} := by
          unfold sound
          simp [ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1]
          refine ⟨by omega,?_⟩
          rintro k (old|rfl)
          · exact ok.2.2.2.2.2.2 k old
          exact ⟨w.1,w.2.1⟩
        exact ⟨bound,rfl,rfl⟩
      cases step
      simp [Preserves,ok,Event.add,Event.remove,Event.reset]
  | pump =>
    simp only [next] at step
    split at step
    · cases step
      simp [Preserves,ok,Event.add,Event.remove,Event.reset]
    next j js h =>
      have d := deliver_ok (shorter ok h) j
      rw [step] at d
      obtain ⟨valid,queue,rest,pop,add⟩ := d
      refine ⟨valid,?_,rest⟩
      change e.remove = [j] at pop
      change e.add = [] at add
      change t.queue = js at queue
      rw [h,add,pop,queue,List.append_nil];rfl

def run (s : Service) : List Cmd → Service × List Event
  | [] => (s,[])
  | a::cs =>
    let (t,e) := next s a
    let (u,es) := run t cs
    (u,e::es)

def execute (s : Service) : List Cmd → Option (Service × List Event)
  | [] => some (s,[])
  | a::cs => do
    let (t,e) ← concrete s a
    let (u,es) ← execute t cs
    return (u,e::es)

theorem after (ok : sound s) (a) : Preserves s (next s a).1 (next s a).2 := preserve ok rfl

theorem correspondence (ok : sound s) (cs) : execute s cs = some (run s cs) := by
  induction cs generalizing s with
  | nil => rfl
  | cons a cs ih => simp [execute,simulation ok,ih (after ok a).1,run]

theorem history (ok : sound s) (cs) :
    let p := run s cs
    sound p.1 ∧ s.queue ++ p.2.flatMap Event.add = p.2.flatMap Event.remove ++ p.1.queue ∧
    p.1.restarts = s.restarts + (p.2.map Event.reset).sum ∧ p.2.length = cs.length := by
  induction cs generalizing s with
  | nil => simp [run,ok]
  | cons a cs ih =>
    obtain ⟨valid,q,r⟩ := after ok a
    obtain ⟨out,order,n,len⟩ := ih valid
    simp only [run,List.flatMap_cons,List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨out,?_,?_,by rw [len]⟩
    · rw [← List.append_assoc,q,List.append_assoc,order,List.append_assoc]
    rw [n,r,Nat.add_assoc]

theorem append_run (s : Service) (xs ys : List Cmd) :
    run s (xs ++ ys) = ((run (run s xs).1 ys).1, (run s xs).2 ++ (run (run s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [run,ih]

end ActorTransfer
