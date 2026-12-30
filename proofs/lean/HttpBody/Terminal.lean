import HttpBody.Accounting

namespace HttpBody
open HttpHost
open KeyValue (Bytes valueCap)

/-- The two ways the limited reader reports EOF have different consequences.
    A buffer growth error need not correspond to a call to the provider. -/
def EvidenceOf (cap : Nat) (b : Read) (xs : List Op) : Prop :=
  match b.stop with
  | .eof =>
    if b.bytes.length ≤ cap then ∃ n, room cap b.bytes n ∧ Op.input (.zero n) ∈ xs
    else b.bytes.length = cap+1 ∧ Op.input .exhausted ∈ xs
  | .failed => (.input .bufferError) ∈ xs ∨
      ∃ n, room cap b.bytes n ∧ Op.input (.fault n) ∈ xs
  | .pending => .release ∈ xs

theorem terminal {cap b xs p c} (ok : consume cap b xs p = some (.closed c)) :
    b = c ∧ xs = c.bytes ∧ EvidenceOf cap c [.input p] := by
  cases p <;> simp [consume,closure] at ok <;>
    obtain ⟨bound,rfl,rfl⟩ := ok <;> simp [EvidenceOf] <;> grind [room]

theorem widen {cap b xs ys} (sub : xs ⊆ ys) (h : EvidenceOf cap b xs) :
    EvidenceOf cap b ys := by
  unfold EvidenceOf at *
  split <;> simp_all only
  · split at h <;> simp_all only
    · obtain ⟨n,a,m⟩ := h; exact ⟨n,a,sub m⟩
    · exact ⟨trivial,sub h.2⟩
  · rcases h with e | ⟨n,a,m⟩
    · exact .inl (sub e)
    · exact .inr ⟨n,a,sub m⟩
  · exact sub h

def began (b : Read) : Cursor → Prop
  | .idle => False
  | .taking c _ | .closed c => b = c

theorem advance {cap s t x b} (safe : Cursor.valid cap s)
    (ok : move cap s x = some t) :
    (began b t → began b s ∨ x = .start b) ∧
    (t = .closed b → s = .closed b ∨ EvidenceOf cap b [x]) := by
  cases s with
  | idle =>
    cases x with
    | post a => cases a <;> cases ok; simp [began]
    | _ => simp [move] at ok <;> grind [began]
  | closed c =>
    have h := (single safe ok).2.2 c rfl
    rw [h]
    simp [began,eq_comm]; grind
  | taking c ys =>
    cases x with
    | release =>
      obtain ⟨rfl,rfl⟩ := closure.mp ok
      simp [began]
      rintro rfl
      simp [EvidenceOf]
    | input p =>
      constructor
      · rcases (transfer safe.1 safe.2 ok).2.2 with ⟨zs,rfl⟩|rfl <;> simp [began]
      · rintro rfl
        exact .inr (terminal ok).2.2
    | _ => contradiction

theorem provenance {cap s t xs b} (safe : Cursor.valid cap s)
    (ok : check cap s xs = some t) :
    (began b t → began b s ∨ .start b ∈ xs) ∧
    (t = .closed b → s = .closed b ∨ EvidenceOf cap b xs) := by
  induction xs generalizing s with
  | nil => cases ok; simp; grind
  | cons x xs ih =>
    obtain ⟨u,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨prior,stop⟩ := advance (b:=b) safe h
    obtain ⟨later,last⟩ := ih (single safe h).1 rest
    constructor
    · grind
    · intro ht
      rcases last ht with e|ev
      · exact (stop e).imp_right (widen (by simp))
      · exact .inr (widen (by simp) ev)

theorem closed {xs b} (h : trace xs = some (.closed b)) :
    .start b ∈ xs.filterMap observe ∧ EvidenceOf valueCap b (xs.filterMap observe) ∧
    received xs = b.bytes ∧ b.bytes.length ≤ valueCap+1 := by
  obtain ⟨origin,cause⟩ := provenance (s:=.idle) (b:=b) trivial h
  exact ⟨(origin rfl).resolve_left id,(cause rfl).resolve_left (by simp),
    (exact_bytes h).2.1.symm,(exact_bytes h).1⟩

theorem success_read {cap b bs} : outcome cap b = some (.pass bs) ↔
    b = ⟨bs,.eof⟩ ∧ bs.length ≤ cap := by
  cases b with
  | mk xs state =>
    cases state <;> simp [outcome]; split <;> grind

theorem successful_post {cap s t bs} (h : move cap s (.post (.pass bs)) = some t) :
    s = .closed ⟨bs,.eof⟩ ∧ t = s ∧ bs.length ≤ cap := by
  cases s <;> simp [move,success_read] at h <;> grind

theorem must_close {cap s t xs bs} (ok : check cap s xs = some t) (safe : Cursor.valid cap s)
    (mem : Op.post (.pass bs) ∈ xs) :
    t = .closed ⟨bs,.eof⟩ ∧ bs.length ≤ cap := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  rw [append_check] at ok
  obtain ⟨i,front,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨j,post,tail⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl,rfl,small⟩ := successful_post post
  exact ⟨(ledger (ledger safe front).1 tail).2.2 _ rfl,small⟩

end HttpBody
