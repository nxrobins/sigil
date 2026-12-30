import Std

/- Byte lexer for the single-file Public fragment. A comment is never
   decoded as program text. Restrict its non-ASCII alphabet to the UTF-8
   em dash used by the checked echo source. -/
namespace SourceCore

abbrev Bytes := List UInt8
abbrev Tokens := List Bytes

def ascii (s : String) : Bytes := s.toUTF8.data.toList

def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def wordByte (b : UInt8) : Bool :=
  digit b || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

def comment : Bytes → Bool
  | [] => true
  | 226 :: 128 :: 148 :: xs => comment xs
  | b :: xs => (b == 9 || b == 13 || (32 ≤ b && b ≤ 126)) && comment xs

/-- Number of bytes *after* the current byte belonging to this piece,
    and whether it is trivia. Read maximal words, including digit runs.
    A digit followed by a letter cannot start a second token here. -/
def piece (b : UInt8) (xs : Bytes) : Option (Nat × Bool) := do
  if b == 32 || b == 9 || b == 10 || b == 13 then return (0,true)
  if b == 47 && xs.head? == some 47 then
    let line := xs.tail.takeWhile (· != 10)
    guard (comment line)
    return (line.length + 1,true)
  if wordByte b then return ((xs.takeWhile wordByte).length,false)
  if (b == 45 && xs.head? == some 62) ||
     ((b == 43 || b == 61) && xs.head? == some 61) then return (1,false)
  guard ([40,41,123,125,59,44,58,33,43,42,60,61].contains b)
  return (0,false)

def emit (skip : Bool) (token : Bytes) (rest : Tokens) :=
  if skip then rest else token :: rest

/-- Left-to-right decomposition of the original bytes. Each constructor
    retains the consumed nonempty prefix, including comments. -/
inductive Spans : Bytes → Tokens → Prop
  | done : Spans [] []
  | step {b xs n skip ts} (cut : piece b xs = some (n,skip))
      (rest : Spans (xs.drop n) ts) :
      Spans (b :: xs) (emit skip (b :: xs.take n) ts)

def scan : Nat → Bytes → Option Tokens
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, b :: xs => do
    let (n,skip) ← piece b xs
    let ts ← scan k (xs.drop n)
    return emit skip (b :: xs.take n) ts

def lex (raw : Bytes) : Option Tokens :=
  if (raw.take 4097).length ≤ 4096 then scan 4096 raw else none

theorem scanned {k raw ts} (h : scan k raw = some ts) : Spans raw ts := by
  induction k generalizing raw ts with
  | zero => cases raw <;> simp [scan] at h; subst ts; exact .done
  | succ k ih =>
    cases raw with
    | nil => simp [scan] at h; subst ts; exact .done
    | cons b xs =>
      simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨n,skip⟩,cut,ts',rest,eq⟩ := h
      exact Option.some.inj eq ▸ Spans.step cut (ih rest)

theorem recovered {raw ts} (h : Spans raw ts) (k : Nat) (cap : raw.length ≤ k) :
    scan k raw = some ts := by
  induction h generalizing k with
  | done => cases k <;> rfl
  | @step b xs n skip ts cut _ ih =>
    cases k with
    | zero => simp at cap
    | succ k =>
      have enough : (xs.drop n).length ≤ k := by
        simp only [List.length_drop,List.length_cons] at *; omega
      simp [scan,cut,ih k enough]

theorem lex_iff (raw ts) :
    lex raw = some ts ↔ raw.length ≤ 4096 ∧ Spans raw ts := by
  unfold lex
  simp only [List.length_take]
  split
  · exact ⟨fun h => ⟨by omega,scanned h⟩, fun h => recovered h.2 _ h.1⟩
  · simp; omega

theorem unambiguous {raw ts us} (a : Spans raw ts) (b : Spans raw us) : ts = us :=
  Option.some.inj ((recovered a raw.length (Nat.le_refl _)).symm.trans (recovered b raw.length (Nat.le_refl _)))


theorem fits {b xs n skip} (cut : piece b xs = some (n,skip)) : n ≤ xs.length := by
  have a := (List.takeWhile_prefix (l := xs) wordByte).length_le
  have c := (List.takeWhile_prefix (l := xs.tail) (· != 10)).length_le
  simp only [List.length_tail] at c
  by_cases empty : xs = []
  · subst xs
    simp [piece,guard] at cut
    repeat' first | split at cut | simp [Option.bind_eq_some_iff] at cut
    all_goals omega
  have pos := List.length_pos_iff.mpr empty
  simp only [piece,guard,Option.bind_eq_bind] at cut
  repeat' first | split at cut | simp [Option.bind_eq_some_iff] at cut
  all_goals omega

/-- Tokens and skipped spans partition all source bytes, without
    truncation or empty chunks, in at most one step per byte. -/
theorem coverage {raw ts} (h : Spans raw ts) :
    ∃ chunks : Tokens, chunks.flatten = raw ∧ (∀ part ∈ chunks, part ≠ []) ∧
      ts.Sublist chunks ∧ chunks.length ≤ raw.length := by
  induction h with
  | done => exact ⟨[],rfl,by simp,.slnil,Nat.le_refl 0⟩
  | @step b xs n skip ts cut _ ih =>
    obtain ⟨chunks,eq,full,sub,cap⟩ := ih
    refine ⟨(b :: xs.take n) :: chunks,?_,?_,?_,?_⟩
    · simp [eq]
    · simp; exact full
    · cases skip
      · exact .cons_cons _ sub
      · exact .cons _ sub
    · simp only [List.length_drop,List.length_cons] at *
      omega

end SourceCore
