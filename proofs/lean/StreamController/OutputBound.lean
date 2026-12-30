import StreamLine.Completion
namespace StreamController.OutputBound
open StreamLine

def slot : Task → Nat
  | .start => 0
  | .read => 1
  | .write .. => 2
  | .closeIn => 2
  | .closeOut => 3

def bound : State → Nat
  | .ready _ t => slot t
  | .pending _ t _ => slot t + 1
  | .held _ (some t) _ => slot t
  | .held _ none _ | .stop _ => 4

def weight (v : View) (s : State) := 2*v.written.length + bound s

variable {p : Policy} {s t : State} {e : Event} {es : List Event}
theorem limit (s) : bound s ≤ 4 := by
  cases s with
  | stop => exact Nat.le_refl _
  | ready _ a | pending _ a _ => cases a <;> simp [bound,slot]
  | held _ x _ => cases x with
    | none => exact Nat.le_refl _
    | some a => cases a <;> simp [bound,slot]

theorem request (v : View) (h : step p s e = some t) :
    weight v s + requests [e] ≤ weight (note v e) t := by
  cases s with
  | stop => cases e <;> contradiction
  | ready k a =>
    cases e with
    | ask n op =>
      simp [step] at h
      obtain ⟨_,_,rfl⟩ := h
      simp [weight,bound,note,requests,Nat.add_assoc]
    | cancel =>
      cases h
      have top := limit (.ready k a)
      simp [weight,bound,requests,note] at *
      omega
    | _ => contradiction
  | pending k a c =>
    cases e with
    | ask => cases c <;> contradiction
    | delay n =>
      simp [step] at h
      obtain ⟨_,rfl⟩ := h
      simp [requests,note]
    | cancel =>
      cases c with
      | true => contradiction
      | false => cases h; simp [weight,bound,requests,note]
    | reply n flag =>
      cases flag with
      | true => cases c <;> contradiction
      | false =>
        simp [step] at h
        obtain ⟨_,rfl⟩ := h
        have top := limit (.pending k a c)
        cases c <;> simp [settle,weight,bound,requests,note] at * <;> omega
    | commit n op xs =>
      simp [step] at h
      obtain ⟨⟨_,rfl,legal⟩,rfl⟩ := h
      cases a with
      | read =>
        cases xs <;> simp [weight,bound,advance,slot,note,StreamLine.request,record,requests]
      | write buf found =>
        have good : xs ≠ [] := by intro eq;subst xs;contradiction
        cases xs with
        | nil => contradiction
        | cons x more =>
          by_cases done : (buf.drop (more.length + 1)).isEmpty = true <;>
            cases found <;> simp [weight,bound,advance,slot,note,StreamLine.request,record,requests,done] <;> omega
      | _ => simp [weight,bound,advance,slot,note,StreamLine.request,record,requests]
  | held k x c =>
    cases e with
    | ask | commit => cases c <;> contradiction
    | cancel =>
      cases c with
      | true => contradiction
      | false => cases h;cases x <;> simp [weight,bound,note,requests]
    | delay =>
      simp [step] at h
      obtain ⟨_,rfl⟩ := h
      simp [requests,note]
    | reply n flag =>
      simp [step] at h
      obtain ⟨_,rfl⟩ := h
      have top := limit (.held k x c)
      cases x <;> cases c <;> cases flag <;>
        simp [weight,bound,note,requests,resume,settle] at * <;> assumption

theorem count (h : replay p es = some s) : requests es ≤ weight (view es) s := by
  rw [← List.reverse_reverse es] at h ⊢
  generalize es.reverse = ys at h ⊢
  induction ys generalizing s with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    rw [List.reverse_cons] at h ⊢
    obtain ⟨t,a,b⟩ := split_run h
    have actual : step p t e = some s := by
      cases x : step p t e <;> simp [run,x] at b ⊢
      assumption
    rw [requests_append,view_snoc]
    exact Nat.le_trans (Nat.add_le_add_right (ih a) _) (request _ actual)

theorem budget (h : replay p es = some s) :
    requests es ≤ 2*(view es).written.length + 4 :=
  Nat.le_trans (count h) (Nat.add_le_add_left (limit s) _)

theorem all (h : replay p es = some s) {pre} (part : pre <+: es) :
    requests pre ≤ 2*(view pre).written.length + 4 := by
  obtain ⟨tail,rfl⟩ := part
  obtain ⟨t,a,_⟩ := split_run h
  exact budget a

end StreamController.OutputBound
