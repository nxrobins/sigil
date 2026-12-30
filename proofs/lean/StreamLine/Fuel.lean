import StreamLine.Controller

namespace StreamLine
open Functional.Pilot

/-- Sum of guest charges for committed reads in generated sessions, which
    have no cancellations. An arbitrary cancelled history may include a
    late transfer that does not invoke the guest. -/
def debit : Event → Nat
  | .commit _ (.read ..) xs => cost xs.toArray
  | _ => 0

def debits (es : List Event) := (es.map debit).sum

theorem debit_append (a b) : debits (a ++ b) = debits a + debits b := by
  simp [debits]

theorem no_wait_cost (n d) : debits (List.replicate d (.delay n)) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,← List.singleton_append,debit_append,ih]
    rfl

theorem debit_turn (q n op xs) :
    debits (turn q n op xs) = debit (.commit n op xs) := by
  simp only [turn,debit_append,no_wait_cost,Nat.add_zero]
  simp [debits,debit]

def reserve (rest : Bytes) : Task → Nat
  | .start | .read | .write _ false => 2*rest.length + 1
  | _ => 0

def balance (rest : Bytes) : Option Task → Nat
  | some t => reserve rest t
  | none => 0

theorem covers (p : Policy) (q : Choice) (n : Nat) (rest : Bytes) (t : Task) :
    let bs := delivered p q rest t
    debit (.commit n (request p t) bs) + balance (remaining rest t bs) (advance t bs)
      ≤ reserve rest t := by
  cases t with
  | start | closeIn | closeOut => simp [request,advance,debit,balance,reserve,remaining]
  | write buf f =>
    cases f <;> simp only [request,debit,advance,remaining,Nat.zero_add] <;>
      split <;> simp [balance,reserve]
  | read =>
    let xs := delivered p q rest .read
    have len : xs.length ≤ rest.length := (List.take_prefix ..).length_le
    have cost_bound : cost xs.toArray ≤ xs.length+1 := by
      simpa [cost] using Nat.succ_le_succ (firstLF_bound xs.toArray)
    change cost xs.toArray + balance (rest.drop xs.length) (advance .read xs) ≤ _
    simp only [advance,List.isEmpty_iff,reserve]
    split
    next h => simp only [balance,reserve]; omega
    next h =>
      have := List.length_pos_iff.mpr h
      cases xs.contains 10 <;> simp only [balance,reserve,List.length_drop] <;> omega

theorem affordable (p schedule fuel n rest t) :
    debits (drive p schedule fuel n rest t) ≤ reserve rest t := by
  induction fuel generalizing n rest t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have enough := covers p (schedule n) n rest t
    simp only [drive,debit_append,debit_turn]
    apply Nat.le_trans _ enough
    apply Nat.add_le_add_left
    cases advance t (delivered p (schedule n) rest t) with
    | none => exact Nat.le_refl 0
    | some => exact ih ..

theorem total_fuel {i engine p sched fuel source es}
    (h : emit i engine p sched fuel source = some es) :
    debits es ≤ 2*source.length + 1 ∧
    ∀ a n id cap xs b, es = a ++ .commit n (.read id cap) xs :: b →
      evaluate i engine xs.toArray = some (through xs,debit (.commit n (.read id cap) xs)) := by
  obtain ⟨_,safe⟩ := budget_cut h
  obtain ⟨checked,grant,rfl⟩ := emit_iff.mp h
  constructor
  · rw [session,if_pos grant]
    exact affordable p sched fuel 0 source .start
  · intro a n id cap xs b decomp
    have all := safe _ List.prefix_rfl
    have act := (all.1 a _ b decomp).1
    have bound : xs.length ≤ cap := act.2
    have same : cap = p.capacity := act.1.2.2.2.1
    exact chunk checked engine xs (Nat.le_trans (same ▸ bound) grant.2.2.2.2)

end StreamLine
