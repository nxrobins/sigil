import StreamController.Controller

namespace StreamController
open StreamLine StreamBudget

/-- In addition to protocol legality, transfers are constrained by the
    independently supplied source. A zero-byte read requires exhaustion. -/
def Physical (m : Memory) : Event → Prop
  | .commit _ (.read ..) xs => xs <+: m.rest ∧ (xs = [] → m.rest = [])
  | _ => True

def Faithful (m : Memory) : List Event → Prop
  | [] => True
  | x::xs => Physical m x ∧ Faithful (change m x) xs

def Models (source : Bytes) (m : Memory) (v : View) :=
  v.received ++ m.rest = source ∧ (EndRead v → m.rest = []) ∧ v.written = m.sink

variable {p : Policy} {m : Memory} {x : Event} {s : State} {c : Pulse} {source : Bytes}
  {v : View} {es : List Event}

theorem produced (a : Granted p) (sel : select p m s c = some x) : Physical m x := by
  cases c with
  | transfer k q =>
    cases s with
    | pending n t z =>
      simp only [select] at sel
      split at sel
      next pos =>
        cases sel
        cases t with
        | read =>
          refine ⟨List.take_prefix ..,?_⟩
          have cap := a.2.2.2.1
          intro h
          simp only [bytes,List.take_eq_nil_iff] at h
          rcases h with h | h <;> first | exact h | omega
        | _ => trivial
      contradiction
    | _ => contradiction
  | issue => cases s <;> first | contradiction | cases sel;trivial
  | _ => cases sel; trivial

theorem models (before : Models source m v) (ok : Physical m x) :
    Models source (change m x) (note v x) := by
  obtain ⟨r,done,out⟩ := before
  cases x with
  | commit n op xs =>
    cases op with
    | read id cap =>
      obtain ⟨part,empty⟩ := ok
      refine ⟨?_,?_,out⟩
      · change (v.received ++ xs) ++ m.rest.drop xs.length = source
        rw [List.append_assoc,←r]
        exact congrArg (v.received ++ ·) (by
          conv => lhs;lhs;rw [List.prefix_iff_eq_take.mp part]
          exact List.take_append_drop ..)
      · rintro ⟨_,_,h⟩
        have z := empty (Prod.mk.inj (Option.some.inj h)).2
        simp [change,z]
    | write => exact ⟨r,done,congrArg (· ++ xs) out⟩
    | _ => exact ⟨r,done,out⟩
  | _ => exact ⟨r,done,out⟩

theorem transfer_log (ok : Faithful m es) (a : Models source m v) :
    Models source (es.foldl change m) (es.foldl note v) := by
  induction es generalizing m v with
  | nil => exact a
  | cons x xs ih => exact ih ok.2 (models a ok.1)

theorem physical_prefix (ok : Faithful m es) {pre} (part : pre <+: es) : Faithful m pre := by
  obtain ⟨more,rfl⟩ := part
  induction pre generalizing m with
  | nil => trivial
  | cons _ _ ih => exact ⟨ok.1,ih ok.2⟩

theorem controlled {i : Image} (valid : checked i = true) (e p f m cs) :
    let r := play (invoke i e) p f m cs
    Faithful m r.events ∧ r.events.foldl change m = r.memory ∧
    r.events.length + r.unused.length = cs.length := by
  induction cs generalizing f m with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons c cs ih =>
    cases a : act (invoke i e) p f m c with
    | none => simp [play,a,Faithful]
    | some next =>
      obtain ⟨x,u,ls⟩ := next
      obtain ⟨grant,sel,_⟩ := (acted valid).mp a
      have here := produced grant sel
      obtain ⟨tail,eq,len⟩ := ih u (change m x)
      simp [play,a,Run.prepend,Faithful,here,tail,eq,Nat.succ_add,len]

theorem first (source : Bytes) : Models source {rest:=source} {} :=
  ⟨rfl,by rintro ⟨_,_,h⟩;contradiction,rfl⟩

end StreamController
