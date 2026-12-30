import ActorBatches.Clients

namespace ActorBatches

abbrev Queues := Array (List Ticket)

def pending (q : Queues) (id : Nat) := q[id]?.getD []

def queues (p : Plan) : Queues :=
  (p.zipIdx.map fun (vs,i) => vs.zipIdx.map fun (v,j) => Ticket.mk i j v).toArray

theorem indexed (p : Plan) (id : Nat) : pending (queues p) id = assigned p id := by
  simp [queues,pending,assigned,List.getElem?_zipIdx]
  cases p[id]? <;> rfl

/-- Consume exactly one planned submission per post, including offers
    that later encounter backpressure. A retry needs a new ordinal. -/
def scan (q : Queues) : List Call → Bool
  | [] => true
  | .service _ :: xs => scan q xs
  | .post t :: xs =>
    match pending q t.client with
    | [] => false
    | v :: vs => if v = t then scan (q.setIfInBounds t.client vs) xs else false

def Tracks (q : Queues) (xs : List Call) := ∀ id, stream xs id <+: pending q id

theorem pop {q : Queues} {t : Ticket} {ts xs}
    (found : pending q t.client = t::ts) :
    Tracks (q.setIfInBounds t.client ts) xs ↔ Tracks q (.post t :: xs) := by
  have room : t.client < q.size := by
    cases h : q[t.client]? with
    | none => simp [pending,h] at found
    | some v => exact (Array.getElem?_eq_some_iff.mp h).choose
  have slot (id) : pending (q.setIfInBounds t.client ts) id =
      if t.client = id then ts else pending q id := by
    unfold pending
    rw [Array.getElem?_setIfInBounds]
    split <;> simp [*]
  apply forall_congr'
  intro id
  rw [slot]
  by_cases eq : t.client = id
  · subst id
    simp [stream,selectClient,found,List.cons_prefix_cons]
  simp [stream,selectClient,eq]

theorem scan_iff (q xs) : scan q xs = true ↔ Tracks q xs := by
  induction xs generalizing q with
  | nil => simp [scan,Tracks,stream]
  | cons a xs ih =>
    cases a with
    | service n => simpa [scan,Tracks,stream,selectClient] using ih q
    | post t =>
      rw [scan]
      cases e : pending q t.client with
      | nil =>
        simp only [Bool.false_eq_true,false_iff]
        intro h
        have u := h t.client
        simp [stream,selectClient,e] at u
      | cons v vs =>
        simp only
        by_cases matchHead : v = t
        · subst v
          rw [if_pos rfl,ih,pop e]
        rw [if_neg matchHead]
        simp only [Bool.false_eq_true,false_iff]
        intro h
        have u := h t.client
        simp [stream,selectClient,e,List.cons_prefix_cons] at u
        exact matchHead u.1.symm

theorem one_pass (p xs) : scan (queues p) xs = true ↔ Ordered p xs := by
  simp only [scan_iff,Tracks,indexed,Ordered]

end ActorBatches
