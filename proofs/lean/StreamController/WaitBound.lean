import StreamController.Guarantee
namespace StreamController.WaitBound
open StreamLine StreamBudget StreamController

def reserve : State → Nat
  | .ready .. => 1
  | .pending _ _ false => 3
  | .pending _ _ true => 2
  | .held _ _ false => 2
  | .held _ _ true => 1
  | .stop _ => 0

def delay : Event → Nat
  | .delay _ => 1
  | _ => 0

def delays (es : List Event) := (es.map delay).sum

variable {p : Policy} {s u : State} {e : Event} {es : List Event}

theorem charge (one : step p s e = some u) :
    1 + reserve u ≤ reserve s + 3 * requests [e] + delay e := by
  cases s with
  | stop => cases e <;> contradiction
  | ready n a =>
    cases e with
    | cancel => cases one; simp [reserve,delay,requests]
    | ask =>
      simp [step] at one
      obtain ⟨_,_,rfl⟩ := one
      simp [reserve,requests,delay]
    | _ => contradiction
  | pending k a c =>
    cases e with
    | ask => cases c <;> contradiction
    | delay n =>
      simp [step] at one
      obtain ⟨_,rfl⟩ := one
      simp [requests,delay,Nat.add_comm]
    | cancel =>
      cases c with
      | true => contradiction
      | false => cases one; simp [reserve,requests,delay]
    | reply n good =>
      cases good with
      | true => cases c <;> contradiction
      | false =>
        simp [step] at one
        obtain ⟨_,rfl⟩ := one
        cases c <;> simp [settle,reserve,requests,delay]
    | commit n op xs =>
      simp [step] at one
      obtain ⟨_,rfl⟩ := one
      cases c <;> simp [reserve,requests,delay]
  | held k x c =>
    cases e with
    | ask | commit => cases c <;> contradiction
    | cancel =>
      cases c with
      | true => contradiction
      | false => cases one; simp [reserve,requests,delay]
    | delay =>
      simp [step] at one
      obtain ⟨_,rfl⟩ := one
      simp [requests,delay,Nat.add_comm]
    | reply n flag =>
      simp [step] at one
      obtain ⟨_,rfl⟩ := one
      cases x <;> cases c <;> cases flag <;> simp [reserve,requests,delay,resume,settle]

theorem total (valid : run p s es = some u) :
    es.length + reserve u ≤ reserve s + 3 * requests es + delays es := by
  induction es generalizing s with
  | nil => simp [delays,requests] at *;cases valid;exact Nat.le_refl _
  | cons x es ih =>
    cases a : step p s x with
    | none => simp [run,a] at valid
    | some t =>
      have tail : run p t es = some u := by simpa [run,a] using valid
      have c := charge a
      have budget := ih tail
      rw [show x :: es = [x] ++ es from rfl, requests_append]
      simp only [delays,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero,List.length_append,List.length_cons,List.length_nil] at *
      omega

theorem per_prefix (valid : replay p es = some u) {pre} (part : pre <+: es) :
    pre.length ≤ 6 * (view pre).written.length + 13 + delays pre := by
  obtain ⟨suffix,rfl⟩ := part
  obtain ⟨mid,h,_⟩ := split_run valid
  have max := total h
  have left : reserve (beginRun p) ≤ 1 := by
    unfold beginRun
    split <;> simp [reserve]
  have spent := OutputBound.budget h
  omega

theorem controller {i : Image} {engine : Engine} {b : Nat} {source : Bytes}
    {cs : List Pulse} {o : Observation}
    (ok : StreamController.drive i engine p b source cs = some o) :
    let es := o.record.report.log.events
    cs.length ≤ 6*o.memory.sink.length+13+delays es+o.unused.length ∧
    ∀ pre, pre <+: es → pre.length ≤ 6*(through source).length+13+delays pre := by
  obtain ⟨_,_,_,u,h,_⟩ := accepted.mp (StreamBudget.bound.mp (checked_record ok)).2
  have all := per_prefix h List.prefix_rfl
  obtain ⟨_,m,count⟩ := effects ok
  rw [m.2.2] at all
  refine ⟨?_,?_⟩
  · rw [←count];exact Nat.add_le_add_right all _
  · intro pre part
    have k := per_prefix h part
    have part' := (prefix_safe ok part).2.2.1.length_le
    omega

end StreamController.WaitBound
