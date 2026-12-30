import HttpHost.Redirect

namespace HttpHost
open KeyValue (Bytes valueCap)

/-- A read records only the bytes observed through take(limit+1).
    EOF here includes the synthetic end of the limited reader. -/
inductive End where
  | pending | failed | eof
  deriving Repr, DecidableEq

structure Read where
  bytes : Bytes
  stop : End
  deriving Repr, DecidableEq

inductive Reply where
  | pending
  | failed
  | response (status : Nat) (location : Option String) (body : Read)
  deriving Repr, DecidableEq

abbrev Peer := Nat → Request → Reply
abbrev Answer := Decision Bytes

def finish (b : Read) : Option Answer :=
  match b.stop with
  | .pending => none
  | .failed => some (.deny (-502))
  | .eof => some (if b.bytes.length > valueCap then .deny (-413) else .pass b.bytes)

inductive Phase where
  | pending
  | failed (code : Int)
  | follow (q : Request)
  | body (b : Read)
  deriving Repr, DecidableEq

def step (p : Parser) (g : Grants) (q : Request) : Reply → Phase
  | .pending => .pending
  | .failed => .failed (-502)
  | .response s l b =>
    if 300 ≤ s ∧ s < 400 then
      match redirect p g q s l with
      | .deny e => .failed e
      | .pass r => .follow r
    else if 400 ≤ s then .failed (-(s : Int)) else .body b

theorem retry {p g q y r} : step p g q y = .follow r ↔
    ∃ s l b, y = .response s l b ∧ 300 ≤ s ∧ s < 400 ∧ redirect p g q s l = .pass r := by
  cases y <;> simp [step,and_assoc]
  (repeat' split) <;> simp_all <;> grind

theorem body_phase {p g q y b} : step p g q y = .body b ↔
    ∃ s l, y = .response s l b ∧ s < 300 := by
  cases y <;> simp [step,and_assoc]
  (repeat' split) <;> simp_all <;> grind

/-- Private record of attempts. A pending exchange may already have sent
    some or all of its payload. No remote commitment is inferred. -/
structure Work where
  requests : List Request
  beats : Nat
  read : Option Read
  done : Option Answer
  deriving Repr, DecidableEq

def prepend (q : Request) (w : Work) : Work :=
  ⟨q :: w.requests,w.beats + 1,w.read,w.done⟩

def run (p : Parser) (g : Grants) (v : Peer) : Nat → Nat → Request → Work
  | 0,_,_ => ⟨[],0,none,some (.deny (-310))⟩
  | n+1,i,q =>
    match step p g q (v i q) with
    | .pending => ⟨[q],0,none,none⟩
    | .failed e => ⟨[q],0,none,some (.deny e)⟩
    | .body b => ⟨[q],1,some b,finish b⟩
    | .follow r => prepend q (run p g v n (i+1) r)

theorem budget (p g v n i q) :
    let w := run p g v n i q
    w.beats ≤ w.requests.length ∧ w.requests.length ≤ n := by
  induction n generalizing i q with
  | zero => simp [run]
  | succ n ih =>
    simp only [run]
    split <;> simp [prepend,ih]

theorem safe {p g v n i q} (h : Authorized g q.url q.method) :
    ∀ a ∈ (run p g v n i q).requests, Authorized g a.url a.method := by
  induction n generalizing i q with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    split <;> simp [h,prepend]
    rename_i r eq
    obtain ⟨_,_,_,_,_,_,e⟩ := retry.mp eq
    obtain ⟨_,_,_,_,ok,_⟩ := redirected.mp e
    exact ih ok

theorem empty_tail (p g v n i q) :
    ∀ a ∈ (run p g v n i q).requests.drop 1, a.fields = [] := by
  induction n generalizing i q with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    split <;> simp [prepend]
    rename_i r eq
    obtain ⟨_,_,_,_,_,_,e⟩ := retry.mp eq
    obtain ⟨_,_,_,_,_,_,_,hr⟩ := redirected.mp e
    have tail := ih (i+1) r
    cases n <;> rw [run] at tail ⊢
    · simp
    split at tail <;> simp_all [prepend]

theorem single {q : Request} (has : q.fields ≠ []) (p g v n i) :
    (run p g v (n+1) i q).requests = [q] := by
  rw [run]
  split <;> try rfl
  rename_i r eq
  obtain ⟨_,_,_,_,_,_,e⟩ := retry.mp eq
  obtain ⟨_,_,empty,_⟩ := redirected.mp e
  contradiction

theorem prefix_safe {p g v n i q xs} (h : Authorized g q.url q.method)
    (sub : xs <+: (run p g v n i q).requests) :
    ∀ a ∈ xs, Authorized g a.url a.method :=
  fun a mem => safe h a (sub.subset mem)

theorem exact_body {p g v n i q bytes}
    (h : (run p g v n i q).done = some (.pass bytes)) :
    (run p g v n i q).read = some ⟨bytes,.eof⟩ ∧ bytes.length ≤ valueCap := by
  induction n generalizing i q with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h ⊢
    split at h <;> simp_all [prepend]
    · rename_i b _
      rcases b with ⟨bs,stop⟩
      cases stop <;> simp [finish] at h
      split at h <;> simp_all
    · exact (ih h).2

end HttpHost
