import Functional.Wasm.Reduction

namespace Functional.Wasm.Spec

/-- Numeric operand height after a successful operation. The call consumes
    the fuel argument only when the host answers. A branch starts its target
    with no operands. -/
def height (n : Nat) : Inst → Nat
  | .get _ | .const32 _ | .const64 _ => n+1
  | .set _ | .add | .mul | .eq | .ltS | .call _ => n-1
  | .eqz | .wrap | .extend | .load8 => n
  | .br _ | .brIf _ | .ret => 0

/-- Bounds on each suffix, independent of local values, input and fuel.
    Loops re-enter with an empty operand stack and the old label popped. -/
def fits : Code → Nat → Nat → Bool
  | .stop, _, _ => true
  | .op i k, d, n => decide (height n i ≤ 2) && fits k d (height n i)
  | .block b k, d, _ | .loop b k, d, _ =>
    decide (d < 3) && fits b (d+1) 0 && fits k d 0
  | .cond t e k, d, _ =>
    decide (d < 3) && fits t (d+1) 0 && fits e (d+1) 0 && fits k d 0

def saved : List Label → Prop
  | [] => True
  | l :: rest => fits l.exit rest.length 0 = true ∧
      fits l.target rest.length 0 = true ∧ saved rest

def space : Focus → Prop
  | .region c lbl ls vs => ls.length ≤ 17 ∧ lbl.length ≤ 3 ∧ vs.length ≤ 2 ∧
      saved lbl ∧ fits c lbl.length vs.length = true
  | .invokeHost _ k lbl ls vs => ls.length ≤ 17 ∧ lbl.length ≤ 3 ∧ vs.length ≤ 2 ∧
      saved lbl ∧ fits k lbl.length (vs.length-1) = true
  | .escape _ n => n ≤ 4
  | .finished _ | .unsupported => True

theorem starts_small (s : Subject) :
    (body s).locals.length + 2 ≤ 17 ∧ fits (body s).code 0 0 = true := by
  cases s with
  | echo => decide +kernel
  | line l => cases l <;> decide +kernel

theorem branch_space (mem : Memory) (f : Nat) (tr : List Event) (d : Nat) (lbl : List Label) (k : Code) (ls : Stack)
    (hl : ls.length ≤ 17) (hd : lbl.length ≤ 3) (hs : saved lbl) :
    space (operation mem (.br d) k lbl ls [] f tr).focus := by
  cases lbl with
  | nil => trivial
  | cons l rest =>
    rw [List.length_cons] at hd
    obtain ⟨ha,hb,hc⟩ := hs
    cases d with
    | zero => exact ⟨hl,by omega,by decide,hc,hb⟩
    | succ => exact ⟨hl,by omega,by decide,hc,ha⟩

theorem operation_space (mem : Memory) (i : Inst) (k : Code) (lbl : List Label)
    (ls vs : Stack) (f : Nat) (tr : List Event)
    (h : space (.region (.op i k) lbl ls vs)) :
    space (operation mem i k lbl ls vs f tr).focus := by
  obtain ⟨hl,hd,hv,hs,hk⟩ := h
  rw [fits,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨hn,hk⟩ := hk
  cases i with
  | br d =>
    cases vs with
    | nil => exact branch_space mem f tr d lbl k ls hl hd hs
    | cons => trivial
  | brIf d =>
    cases vs with
    | nil => trivial
    | cons v tail =>
      cases v <;> cases tail <;> try trivial
      simp only [operation]
      split <;> exact ⟨hl,hd,by decide,hs,hk⟩
  | ret =>
    cases vs with
    | nil => trivial
    | cons v tail =>
      cases v <;> cases tail <;> try trivial
      exact Nat.succ_le_succ hd
  | call => exact ⟨hl,hd,hv,hs,hk⟩
  | get =>
    simp only [operation]
    split
    · exact ⟨hl,hd,hn,hs,hk⟩
    · trivial
  | set =>
    cases vs with
    | nil => trivial
    | cons v tail =>
      simp only [operation]
      split
      · exact ⟨by simpa using hl,hd,hn,hs,hk⟩
      · trivial
  | load8 =>
    cases vs with
    | nil => trivial
    | cons v tail =>
      cases v with
      | i64 => trivial
      | i32 =>
        simp only [operation]
        split
        · exact ⟨hl,hd,hn,hs,hk⟩
        · trivial
  | const32 | const64 => exact ⟨hl,hd,hn,hs,hk⟩
  | wrap | extend | eqz =>
    cases vs with
    | nil => trivial
    | cons v tail => cases v <;> first | trivial | exact ⟨hl,hd,hn,hs,hk⟩
  | add | mul | eq | ltS =>
    cases vs with
    | nil => trivial
    | cons v tail =>
      cases v <;> cases tail <;> try trivial
      rename_i _ w _
      cases w <;> first | trivial | exact ⟨hl,hd,hn,hs,hk⟩


theorem reduce_space (mem : Memory) (r : Redex) (h : space r.focus) :
    space (reduce mem r).focus := by
  rcases r with ⟨pc,f,tr⟩
  cases pc with
  | finished | unsupported => trivial
  | escape v n =>
    cases n with
    | zero => cases v <;> trivial
    | succ n => exact Nat.le_of_succ_le h
  | invokeHost addr k lbl ls vs =>
    obtain ⟨hl,hd,hv,hs,hk⟩ := h
    cases addr with
    | succ => trivial
    | zero =>
      cases vs with
      | nil => trivial
      | cons v tail =>
        cases v with
        | i64 => trivial
        | i32 =>
          simp only [reduce]
          split
          · cases f with
            | zero => exact Nat.succ_le_succ hd
            | succ => exact ⟨hl,hd,Nat.le_of_succ_le hv,hs,hk⟩
          · trivial
  | region c lbl ls vs =>
    cases c with
    | op => exact operation_space _ _ _ _ _ _ _ _ h
    | stop =>
      cases vs <;> cases lbl <;> try trivial
      obtain ⟨hl,hd,_,⟨he,_,hs⟩,_⟩ := h
      exact ⟨hl,Nat.le_of_succ_le hd,by decide,hs,he⟩
    | block b k | loop b k =>
      cases vs <;> try trivial
      obtain ⟨hl,hd,_,hs,hk⟩ := h
      have h0 := hk
      rw [fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hk
      obtain ⟨⟨hd',hi⟩,he⟩ := hk
      first
        | exact ⟨hl,hd',by decide,⟨he,he,hs⟩,hi⟩
        | exact ⟨hl,hd',by decide,⟨he,h0,hs⟩,hi⟩
    | cond t e k =>
      cases vs with
      | nil => trivial
      | cons v tail =>
        cases v <;> cases tail <;> try trivial
        obtain ⟨hl,hd,_,hs,hk⟩ := h
        rw [fits,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hk
        obtain ⟨⟨⟨hd',ht⟩,he⟩,hk⟩ := hk
        refine ⟨hl,hd,by decide,hs,?_⟩
        simp only [fits,Bool.and_eq_true]
        split <;> first | exact ⟨⟨hd',ht⟩,hk⟩ | exact ⟨⟨hd',he⟩,hk⟩

def segments : Focus → Nat
  | .region _ lbl _ _ | .invokeHost _ _ lbl _ _ => lbl.length
  | _ => 0

theorem segments_bound {pc : Focus} (h : space pc) : segments pc ≤ 3 := by
  cases pc with
  | region | invokeHost => exact h.2.1
  | _ => exact Nat.zero_le _

end Functional.Wasm.Spec
