import KvIdentity.Footprint

namespace KvIdentity
open KeyValue

structure Touch where
  role : Role
  address : Address
  before : Option Nat
  after : Option Nat
  deriving DecidableEq, Repr

structure Ticket where
  event : Entry
  touches : List Touch
  deriving DecidableEq, Repr

def mark (d : Disk) (s : Slot) (a : Act) (r : Role) : Touch :=
  let addr := site s r
  ⟨r,addr,(d.files addr).map File.id,((changeAt d s a).files addr).map File.id⟩

def stamped (d : Disk) (e : Entry) : Ticket :=
  ⟨e,match e with
     | .action s a => (roles a).map (mark d s a)
     | _ => []⟩

def stamp (d : Disk) : Journal → List Ticket
  | [] => []
  | e::es => stamped d e :: stamp (step d e) es

theorem recover (d j) : (stamp d j).map Ticket.event = j := by
  induction j generalizing d with
  | nil => rfl
  | cons e es ih => simp [stamp,ih,stamped]

theorem stamp_append (d a b) :
    stamp d (a ++ b) = stamp d a ++ stamp (applyLog d a) b := by
  induction a generalizing d with
  | nil => rfl
  | cons e es ih => simp [stamp,ih,applyLog]

theorem stamp_prefix {d : Disk} {j k : Journal} (part : j <+: k) :
    stamp d j <+: stamp d k := by
  obtain ⟨rest,rfl⟩ := part
  rw [stamp_append]; exact List.prefix_append _ _

theorem all_cuts {d : Disk} {j : Journal} {log : List Ticket} :
    log <+: stamp d j ↔ ∃ part, part <+: j ∧ log = stamp d part := by
  constructor
  · intro short
    induction log generalizing d j with
    | nil => exact ⟨[],List.nil_prefix,rfl⟩
    | cons t ts ih =>
      cases j with
      | nil => simp [stamp] at short
      | cons e es =>
        rw [stamp,List.cons_prefix_cons] at short
        obtain ⟨part,sub,eq⟩ := ih short.2
        exact ⟨e::part,List.cons_prefix_cons.mpr ⟨rfl,sub⟩,by rw [stamp,short.1,eq]⟩
  · rintro ⟨part,sub,rfl⟩; exact stamp_prefix sub

theorem at_ordinal {d : Disk} {pre tail : List Ticket} {t : Ticket} {j : Journal}
    (seen : pre ++ t :: tail = stamp d j) :
    t = stamped (applyLog d (pre.map Ticket.event)) t.event ∧
      pre = stamp d (pre.map Ticket.event) := by
  have eq := recover d j
  rw [← seen,List.map_append,List.map_cons] at eq
  rw [← eq,stamp_append,stamp] at seen
  have same : pre = stamp d (pre.map Ticket.event) := by
    have lens : (stamp d (pre.map Ticket.event)).length = pre.length := by
      simpa using congrArg List.length (recover d (pre.map Ticket.event))
    have h := congrArg (List.take pre.length) seen
    rwa [List.take_left,List.take_left' lens] at h
  rw [← same] at seen
  exact ⟨(List.cons.inj (List.append_cancel_left seen)).1,same⟩

end KvIdentity
