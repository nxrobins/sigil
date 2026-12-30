import HttpBody.Terminal

namespace HttpBody.Recover
open HttpHost (Read Answer)
open KeyValue (Bytes)

/-- Recover a read without knowing in advance what bytes, length or status
    to expect. The possible terminal is constrained to the final event. -/
def recover (cap : Nat) (seen : Bytes) : List Pull → Option Read
  | [] => some ⟨seen,.pending⟩
  | .data n ds :: ps =>
    if 1 ≤ ds.length ∧ ds.length ≤ n ∧ n ≤ cap+1-seen.length then recover cap (seen ++ ds) ps
    else none
  | .interrupted n :: ps =>
    if 1 ≤ n ∧ n ≤ cap+1-seen.length then recover cap seen ps else none
  | .fault n :: ps =>
    if 1 ≤ n ∧ n ≤ cap+1-seen.length ∧ ps = [] then some ⟨seen,.failed⟩ else none
  | .zero n :: ps =>
    if 1 ≤ n ∧ n ≤ cap+1-seen.length ∧ ps = [] then some ⟨seen,.eof⟩ else none
  | .exhausted :: ps =>
    if seen.length = cap + 1 ∧ ps = [] then some ⟨seen,.eof⟩ else none
  | .bufferError :: ps =>
    if ps = [] then some ⟨seen,.failed⟩ else none

theorem committed {cap xs ps b} (h : recover cap xs ps = some b) :
    xs <+: b.bytes := by
  induction ps generalizing xs with
  | nil => cases h; exact List.prefix_refl _
  | cons p ps ih =>
    cases p
    · rw [recover] at h
      split at h
      · exact (List.prefix_append ..).trans (ih h)
      · contradiction
    · rw [recover] at h
      split at h
      · exact ih h
      · contradiction
    all_goals rw [recover] at h; split at h <;> cases h <;> exact List.prefix_refl _

def finalOp : Option Answer → Op
  | none => .release
  | some a => .post a

def lawful (cap : Nat) (b : Read) : Option Answer → Prop
  | none => True
  | some a => outcome cap b = some a

theorem trailer {cap} {ps : List Pull} {b a} :
    check cap (.closed b) (ps.map Op.input ++ [finalOp a]) = some (.closed b) ↔
    ps = [] ∧ lawful cap b a := by
  cases ps with
  | cons p ps => simp [check,move]
  | nil =>
    cases a <;> simp [check,move,finalOp,lawful] <;> grind

theorem result {cap xs} {ps : List Pull} {b a} :
    check cap (.taking b xs) (ps.map Op.input ++ [finalOp a]) = some (.closed b) ↔
    recover cap xs ps = some b ∧ lawful cap b a := by
  induction ps generalizing xs with
  | nil =>
    cases a <;> simp [check,finalOp,move,closure,recover,lawful] <;> grind [outcome]
  | cons p ps ih =>
    cases p with
    | data n ds =>
      simp [check,move,consume,recover,room,Option.bind_eq_some_iff,and_assoc,ih]
      grind [committed]
    | interrupted n =>
      simp [check,move,consume,recover,room,Option.bind_eq_some_iff,and_assoc,ih]
      grind [committed]
    | _ =>
      simp [check,move,consume,recover,room,closeAt,Option.bind_eq_some_iff] <;> grind [trailer]

theorem bounded {cap xs ps b} (lim : List.length xs ≤ cap+1)
    (h : recover cap xs ps = some b) : b.bytes.length ≤ cap+1 := by
  induction ps generalizing xs with
  | nil => cases h; exact lim
  | cons p ps ih =>
    cases p
    · rw [recover] at h
      split at h
      · apply ih _ h; rw [List.length_append];omega
      · contradiction
    · rw [recover] at h
      split at h
      · exact ih lim h
      · contradiction
    all_goals rw [recover] at h; split at h <;> cases h <;> exact lim

/-- A complete isolated read followed by worker exit or result posting.
    Compute the bytes and cause from the pulls before matching the expected
    response. Other projections still enforce worker and peer history. -/
theorem independent {cap} {ps : List Pull} {b a} :
    check cap .idle (.start b :: (ps.map Op.input ++ [finalOp a])) = some (.closed b) ↔
    recover cap [] ps = some b ∧
      (a = none ∨ (b.stop = .eof ∧ b.bytes.length ≤ cap ∧ a = some (.pass b.bytes)) ∨
      (b.stop = .eof ∧ b.bytes.length = cap+1 ∧ a = some (.deny (-413))) ∨
      (b.stop = .failed ∧ a = some (.deny (-502)))) := by
  rw [check,move]
  by_cases h : b.bytes.length ≤ cap + 1
  · rw [if_pos h,Option.bind_some,result]
    cases b with
    | mk bytes endState =>
      cases a <;> cases endState <;> simp [lawful,outcome] <;> grind
  · have no : recover cap [] ps ≠ some b := fun r => h (bounded (Nat.zero_le _) r)
    simp [h,no]

end HttpBody.Recover
