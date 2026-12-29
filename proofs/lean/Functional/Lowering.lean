import Functional.Pilot.Check

namespace Functional.Lowering

/-- A2 groups the two adjacent instructions inserted at the end of a loop
    header. Its logical PC is the slot number plus the phase inside that slot.
    Neither jump nor branch can enter the middle of such a pair. -/
inductive Slot where
  | plain (op : Op)
  | metered (cond body exit : Nat)
deriving DecidableEq, Repr

def insert (op : Op) : Slot :=
  match op with
  | .loop c yes no => .metered c yes no
  | .lit .. | .move .. | .add .. | .mul .. | .sub .. | .divS .. | .lt .. | .eq ..
  | .load8 .. | .ret .. | .jump .. | .branch .. => .plain op

structure Image where
  types : List Ty
  blocks : List (List Slot)

/-- Reference lowering only for the fragment without allocation, calls,
    handlers or memory rewriting. -/
def lower (p : Program) : Image :=
  ⟨p.types, p.blocks.map (List.map insert)⟩

def instructions : Slot → List (List Nat)
  | .plain op => [op.words]
  | .metered c yes no => [[11,1,0,0,0],[9,c,yes,no,0]]

def imageBytes (q : Image) : List UInt8 :=
  let ts := q.types.map fun t => if t = .i64 then 0 else 1
  let bs := q.blocks.flatMap fun b =>
    let ops := b.flatMap instructions
    ops.length :: ops.flatten
  ([1,ts.length] ++ ts ++ [q.blocks.length] ++ bs).flatMap little

/-- Exact translation validation. A1 must be the same image and A2 must
    match the reference insertion. No untrusted witness selects the program. -/
def validate (a0 a1 a2 : ByteArray) : Option Program := do
  let p ← decode a0
  guard (a1.data == a0.data && a2.data.toList == imageBytes (lower p))
  return p

theorem validated {a0 a1 a2 : ByteArray} {p : Program} (h : validate a0 a1 a2 = some p) :
    decode a0 = some p ∧ a1 = a0 ∧ decode a1 = some p ∧ a2.data.toList = imageBytes (lower p) := by
  unfold validate at h
  cases hd : decode a0 with
  | none => simp [hd] at h
  | some q =>
    by_cases he : a1.data = a0.data ∧ a2.data.toList = imageBytes (lower q)
    · have h1 := ByteArray.ext he.1
      have hq : q = p := by simpa [hd, he.1, he.2, guard] using h
      subst q
      exact ⟨rfl, h1, h1.symm ▸ hd, he.2⟩
    · simp [hd, guard, he] at h
      cases h

def slotAt (q : Image) (f : Frame) : Option Slot := do
  let b ← q.blocks[f.block]?
  b[f.pc]?

theorem validates_reference {p : Program} {raw : ByteArray} (hd : decode raw = some p) :
    validate raw raw (imageBytes (lower p)).toByteArray = some p := by
  simp [validate, hd, guard]

theorem fetch_insert (p : Program) (f : Frame) :
    slotAt (lower p) f = (fetch p f).map insert := by
  simp [slotAt, lower, fetch, List.getElem?_map]
  cases p.blocks[f.block]? <;> simp [List.getElem?_map]

inductive View where
  | aligned (result : Transition)
  | pending (s : State) (cond body exit : Nat)

def charged (s : State) (f : Nat) : State :=
  { s with fuel := f, trace := .debit :: s.trace }

/-- Each tick executes one physical instruction. An unsuccessful debit
    neither consumes fuel nor advances to the pending branch. -/
def tick (q : Image) : View → View
  | .aligned (.next s) =>
    match slotAt q s.frame with
    | none => .aligned (.failed .badPC s)
    | some (.plain op) => .aligned (exec s op)
    | some (.metered x yes no) =>
      match s.fuel with
      | 0 => .aligned (.failed .exhausted s)
      | f+1 => .pending (charged s f) x yes no
  | .pending s x yes no => .aligned (s.choose x yes no)
  | other => other

def execute (q : Image) : Nat → View → View
  | 0, t => t
  | n+1, t => execute q n (tick q t)

theorem compose (q : Image) (m n : Nat) (t : View) :
    execute q (m+n) t = execute q n (execute q m t) := by
  induction m generalizing t with
  | zero => simp [execute]
  | succ m ih => rw [Nat.succ_add, execute, execute, ih]

theorem retired (q : Image) {t : View} (h : tick q t = t) (n : Nat) :
    execute q n t = t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [execute, h, ih]

def InFlight (p : Program) (s : State) (v : View) : Prop :=
  ∃ x yes no f, fetch p s.frame = some (.loop x yes no) ∧ s.fuel = f+1 ∧
    v = .pending (charged s f) x yes no

theorem one_tick (p : Program) (s : State) :
    tick (lower p) (.aligned (.next s)) = .aligned (step p s) ∨
    InFlight p s (tick (lower p) (.aligned (.next s))) := by
  rw [tick, fetch_insert, step]
  cases hi : fetch p s.frame with
  | none => exact .inl rfl
  | some op =>
    cases op <;> try exact .inl rfl
    rename_i c yes no
    cases hf : s.fuel with
    | zero => left; simp [insert, exec, hf]
    | succ f =>
      right
      refine ⟨c, yes, no, f, hi, hf, ?_⟩
      simp [insert]

theorem pending_step {p : Program} {s : State} {v : View} (h : InFlight p s v) :
    tick (lower p) v = .aligned (step p s) := by
  obtain ⟨x, yes, no, f, hi, hf, rfl⟩ := h
  simp [tick, step, hi, exec, hf, charged]

theorem refusal (p : Program) (s : State) (x yes no : Nat)
    (hi : fetch p s.frame = some (.loop x yes no)) (hf : s.fuel = 0) :
    tick (lower p) (.aligned (.next s)) = .aligned (.failed .exhausted s) := by
  simp [tick, fetch_insert, hi, insert, hf]

theorem instruction_cost (p : Program) (s : State) :
    ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ execute (lower p) d (.aligned (.next s)) = .aligned (step p s) := by
  rcases one_tick p s with h | h
  · exact ⟨1, by decide, by decide, h⟩
  · exact ⟨2, by decide, by decide, pending_step h⟩

/-- In either direction there is no unconstrained target prefix. Every
    in-flight prefix ends after exactly one successful debit, and its very
    next instruction finishes the very same source loop step. -/
def Explains (p : Program) (k n : Nat) (r : Transition) (v : View) : Prop :=
  (n ≤ 2*k ∧ v = .aligned r) ∨
    (n ≤ 2*k + 1 ∧ ∃ s, r = .next s ∧ InFlight p s v)

theorem prefixes (p : Program) (s : State) (n : Nat) :
    ∃ k, k ≤ n ∧ Explains p k n (run p k s)
      (execute (lower p) n (.aligned (.next s))) := by
  induction n with
  | zero => exact ⟨0, by decide, .inl ⟨by decide, rfl⟩⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := ih
    rw [compose, execute, execute]
    rcases h with ⟨hn, h⟩ | ⟨hn, t, ht, h⟩
    · rw [h]
      cases hr : run p k s with
      | next t =>
        rcases one_tick p t with he | he
        · refine ⟨k+1, by omega, .inl ⟨by omega, ?_⟩⟩
          rw [Pilot.sequence, hr]
          cases hs : step p t <;> simp [Pilot.resume, run, hs, he]
        · exact ⟨k, by omega, .inr ⟨by omega, t, hr, he⟩⟩
      | done v t =>
        refine ⟨k+1, by omega, .inl ⟨by omega, ?_⟩⟩
        rw [Pilot.sequence, hr]; rfl
      | failed f t =>
        refine ⟨k+1, by omega, .inl ⟨by omega, ?_⟩⟩
        rw [Pilot.sequence, hr]; rfl
    · refine ⟨k+1, by omega, .inl ⟨by omega, ?_⟩⟩
      rw [Pilot.sequence, ht, pending_step h]
      cases hs : step p t <;> simp [Pilot.resume, run, hs]


/-- Every finite source prefix has a matching target boundary, with at
    most one extra tick per source step. A stopped state stays stopped. -/
theorem checkpoints (p : Program) (s : State) (n : Nat) :
    ∃ m, n ≤ m ∧ m ≤ 2*n ∧ execute (lower p) m (.aligned (.next s)) = .aligned (run p n s) := by
  induction n generalizing s with
  | zero => exact ⟨0, by decide, by decide, rfl⟩
  | succ n ih =>
    obtain ⟨d, hd, hb, eq⟩ := instruction_cost p s
    rw [run]
    cases he : step p s <;> rw [he] at eq
    · rename_i t
      obtain ⟨m, hm, hu, hr⟩ := ih t
      exact ⟨d + m, by omega, by omega, by rw [compose, eq, hr]⟩
    · refine ⟨d + n, by omega, by omega, ?_⟩
      rw [compose, eq]
      exact retired _ rfl n
    · refine ⟨d + n, by omega, by omega, ?_⟩
      rw [compose, eq]
      exact retired _ rfl n

theorem terminal_agreement (p : Program) (s : State) (n m : Nat)
    (bound : 2*n ≤ m) (done : ∀ t, run p n s ≠ .next t) :
    execute (lower p) m (.aligned (.next s)) = .aligned (run p n s) := by
  obtain ⟨k, _, hk⟩ := prefixes p s m
  have hl : n ≤ k := by
    rcases hk with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  have same : run p k s = run p n s := by
    rw [← Nat.add_sub_of_le hl, Pilot.sequence]
    cases he : run p n s with
    | next t => exact (done t he).elim
    | done => rfl
    | failed => rfl
  rcases hk with ⟨_, he⟩ | ⟨_, t, ht, _⟩
  · rw [he, same]
  · exact (done t (same.symm.trans ht)).elim

theorem validated_prefix {a0 a1 a2 : ByteArray} {p : Program}
    (h : validate a0 a1 a2 = some p) (s : State) (m : Nat) :
    decode a1 = some p ∧ a2.data.toList = imageBytes (lower p) ∧
    ∃ k, k ≤ m ∧ Explains p k m (run p k s)
      (execute (lower p) m (.aligned (.next s))) :=
  ⟨(validated h).2.2.1, (validated h).2.2.2, prefixes p s m⟩

theorem validated_line {a0 a1 a2 : ByteArray} {p : Program}
    (h : validate a0 a1 a2 = some p) (hc : Pilot.checkLine a0 = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget m : Nat)
    (hm : 40 * (xs.size+1) ≤ m) :
    let n := 20 * (xs.size+1)
    let start := initial p xs budget
    Pilot.Meets p xs budget n ∧
      execute (lower p) m (.aligned (.next start)) = .aligned (run p n start) := by
  obtain ⟨q, hq, _, _, correct⟩ := Pilot.checkLine_sound hc
  have he := decode_unique (validated h).1 hq
  subst q
  let n := 20 * (xs.size+1)
  have good := correct xs hx budget n (Nat.le_refl _)
  refine ⟨good, terminal_agreement p _ n m (by unfold n; omega) ?_⟩
  have outcome := good.2
  split at outcome
  · obtain ⟨t, v, hr, _⟩ := outcome
    rw [hr]
    simp
  · obtain ⟨t, hr, _⟩ := outcome
    rw [hr]
    simp

theorem validated_echo {a0 a1 a2 : ByteArray}
    (h : validate a0 a1 a2 = some Pilot.echo)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget m : Nat) (hm : 8 ≤ m) :
    ∃ t v, execute (lower Pilot.echo) m (.aligned (.next (initial Pilot.echo xs budget))) =
      .aligned (.done v t) ∧
      v.toNat = 1024 * 2^32 + xs.size ∧ output t v = some xs ∧
      t.memory.bytes = xs ∧ t.trace = [.returned v] ∧ t.fuel = budget := by
  obtain ⟨_, t, v, hr, post⟩ := Pilot.echo_correct (validated h).1 xs hx budget 0
  change run Pilot.echo 4 _ = _ at hr
  have endrun := terminal_agreement Pilot.echo (initial Pilot.echo xs budget) 4 m hm
    (by rw [hr]; simp)
  exact ⟨t, v, endrun.trans (congrArg View.aligned hr), post⟩

end Functional.Lowering
