import ActorBatches.Prefix

namespace ActorBatches
open ActorTransfer
open ActorCounter (modulus)

/-- Identities and sequence numbers live only in the private schedule.
    The worker sees exactly two words in a system message. -/
structure Payload where
  expected : Nat
  steps : Nat
  deriving Repr, DecidableEq

structure Ticket where
  client : Nat
  ordinal : Nat
  data : Payload
  deriving Repr, DecidableEq

abbrev Plan := List (List Payload)

inductive Call where
  | post (ticket : Ticket)
  | service (limit : Nat)
  deriving Repr, DecidableEq

def packet (t : Ticket) : Cmd := send t.data.expected t.data.steps

def fits : Call → Bool
  | .post t => decide (t.client < modulus ∧ t.ordinal < modulus ∧
      t.data.expected < modulus ∧ t.data.steps < modulus)
  | .service n => decide (n < modulus)

def selectClient (id : Nat) : Call → Option Ticket
  | .post t => if t.client = id then some t else none
  | .service _ => none

def stream (xs : List Call) (id : Nat) := xs.filterMap (selectClient id)

def assigned (p : Plan) (id : Nat) : List Ticket :=
  (p[id]?.getD []).zipIdx.map fun (v,i) => ⟨id,i,v⟩

def Ordered (p : Plan) (xs : List Call) : Prop :=
  ∀ id, stream xs id <+: assigned p id

def ordered (p : Plan) (xs : List Call) : Bool :=
  xs.all fun a => match a with
    | .service _ => true
    | .post t => decide (stream xs t.client <+: assigned p t.client)

theorem visible {t xs} (offered : Call.post t ∈ xs) : t ∈ stream xs t.client := by
  exact List.mem_filterMap.mpr ⟨_,offered,by simp [selectClient]⟩

theorem ordered_iff {p xs} : ordered p xs = true ↔ Ordered p xs := by
  rw [ordered,List.all_eq_true]
  constructor
  · intro all id
    by_cases empty : stream xs id = []
    · simp [empty]
    obtain ⟨t,mem⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨a,here,h⟩ := List.mem_filterMap.mp mem
    cases a with
    | service => contradiction
    | post k =>
      simp [selectClient] at h
      rw [← h.1]
      exact of_decide_eq_true (all (.post k) here)
  intro ok a _
  cases a with
  | service => rfl
  | post k => exact decide_eq_true (ok _)

theorem slice {xs ys p} (ok : Ordered p ys) (pre : xs <+: ys) : Ordered p xs := by
  intro id
  obtain ⟨zs,rfl⟩ := pre
  apply List.IsPrefix.trans _ (ok id)
  exact ⟨stream zs id,by simp [stream]⟩

theorem serial_numbers (p : Plan) (id) :
    (assigned p id).map Ticket.ordinal = List.range (p[id]?.getD []).length := by
  simp [assigned,Function.comp_def,List.range_eq_range']

theorem numbers {p xs} (h : Ordered p xs) (id) :
    (stream xs id).map Ticket.ordinal = List.range (stream xs id).length := by
  obtain ⟨ys,eq⟩ := h id
  have a := serial_numbers p id
  have len : (assigned p id).length = (p[id]?.getD []).length := by simp [assigned]
  rw [← eq] at a len
  rw [List.map_append] at a
  have v := congrArg (List.take (stream xs id).length) a
  rw [List.take_left' (List.length_map ..),List.take_range] at v
  rw [v,Nat.min_eq_left (by simp only [List.length_append] at len;omega)]

theorem no_duplicate {p xs} (ok : Ordered p xs) (id) :
    ((stream xs id).map Ticket.ordinal).Nodup := by
  rw [numbers ok]
  exact List.nodup_range

theorem reentry_refused {p xs ys zs t u} (id : t.client = u.client)
    (same : t.ordinal = u.ordinal) :
    ordered p (xs ++ .post t :: (ys ++ .post u :: zs)) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have nd := no_duplicate (ordered_iff.mp ok) t.client
  simp only [stream,List.filterMap_append,List.filterMap_cons,selectClient,
    ← id,if_true,List.map_append,List.map_cons] at nd
  have bad := (List.nodup_append.mp nd).2.1
  simp [same] at bad

end ActorBatches
