import RuntimeImports.Witness

namespace StreamBudget.Endpoint
open RuntimeImports

abbrev Plan := List (Stage × Request)

def actions (xs : Plan) := xs.map Prod.snd
def events (l s xs) := run l s (actions xs)

/-- Pair each completed internal event with its phase. Suffixes after
    the first trap are absent from the execution, even if planned. -/
def first (xs : Plan) (es : List Event) : Option (Stage × Event) :=
  ((xs.map Prod.fst).zip es).find? (fun z => !z.2.ok)

def render (b : Nat) (tag : Option (Stage × Event)) (used : Nat) : List Int :=
  match tag with
  | none => [0,Int.ofNat used]
  | some (.entry,.exhausted) => [1,Int.ofNat b]
  | some _ => [2,0]

variable {s : State} {l b : Nat} {xs : Plan}

theorem stopped {p q} (err : (step l s q).ok = false) :
    first ((p,q)::xs) (events l s ((p,q)::xs)) = some (p,step l s q) ∧
    events l s ((p,q)::xs) = [step l s q] := by
  simp [first,events,actions,run,err]

theorem passed {p q} (ok : (step l s q).ok = true) :
    first ((p,q)::xs) (events l s ((p,q)::xs)) = first xs (events l (after l s q) xs) ∧
    events l s ((p,q)::xs) = step l s q :: events l (after l s q) xs := by
  simp [first,events,actions,run,ok,after]

theorem all_ok : first xs (events l s xs) = none ↔ (events l s xs).all Event.ok = true := by
  induction xs generalizing s with
  | nil => simp [first,events,actions,run]
  | cons x xs ih =>
    obtain ⟨p,q⟩ := x
    cases h : (step l s q).ok with
    | true =>
      rw [(passed h).1,(passed h).2,List.all_cons,h]
      exact ih
    | false => rw [(stopped h).1,(stopped h).2];simp [h]

theorem successful {p s e} (ok : Event.ok e = true) (b) :
    ∃ v, reply p b s e = .done v := by
  unfold reply
  rw [if_pos ok]
  split <;> exact ⟨_,rfl⟩

theorem exact (l b s xs) :
    Probe.invoke l b s xs = render b (first xs (events l s xs))
      (b - (post s (events l s xs)).fuel) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,q⟩ := x
    rw [Probe.invoke]
    cases h : (step l s q).ok with
    | true =>
      obtain ⟨v,yes⟩ := successful (p:=p) (s:=s) h b
      rw [yes,(passed h).1,(passed h).2]
      exact ih _
    | false =>
      rw [(stopped h).1]
      unfold reply
      rw [if_neg (by simp [h])]
      cases p <;> cases step l s q <;> rfl

theorem account (v : s.valid l) (limit : s.fuel ≤ b) (xs : Plan) :
    Probe.invoke l b s xs = render b (first xs (events l s xs))
      ((b-s.fuel) + spent (events l s xs)) := by
  have paid : (post s (events l s xs)).fuel + spent (events l s xs) = s.fuel :=
    (prefixes v (List.prefix_refl (run l s (actions xs)))).2.1
  rw [exact]
  congr 1
  omega

theorem receipt {cost : Nat} (v : s.valid l) (fresh : s.fuel = b) :
    Probe.invoke l b s xs = [0,Int.ofNat cost] ↔
    (events l s xs).all Event.ok = true ∧ spent (events l s xs) = cost := by
  rw [account v (Nat.le_of_eq fresh),← all_ok,fresh,Nat.sub_self,Nat.zero_add]
  cases first xs (events l s xs) with
  | none => simp [render] <;> omega
  | some x =>
    obtain ⟨p,e⟩ := x
    cases p <;> cases e <;> simp [render]

theorem report {charge : Nat} :
    Probe.invoke l b s xs = [1,Int.ofNat charge] ↔
    first xs (events l s xs) = some (.entry,.exhausted) ∧ b = charge := by
  rw [exact]
  cases first xs (events l s xs) with
  | none => simp [render]
  | some x =>
    obtain ⟨p,e⟩ := x
    cases p <;> cases e <;> simp [render] <;> omega

end StreamBudget.Endpoint
