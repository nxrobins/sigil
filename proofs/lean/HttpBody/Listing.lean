import HttpBody.Delivery

namespace HttpBody.Listing
open HttpHost KeyValue
open HttpExchange.Listing (Graph walk)

/-- Empty rows are unwinding or unreachable. Row 24 is a return
    sentinel. The read_to_end call at block 5 can remain outstanding. -/
def graph : Graph := [
  [1],[2],[3],[4],[5],[6],[7],[8],[10,11,9],[],[12],[23],
  [14,13],[15],[17],[16],[17],[24],[],[],[],[],[],[15]]

inductive Branch where
  | noneYet | waiting | failed | tooLong | complete
  deriving DecidableEq, Repr

def branch (cap : Nat) : Cursor → Branch
  | .idle => .noneYet
  | .taking .. | .closed ⟨_,.pending⟩ => .waiting
  | .closed ⟨_,.failed⟩ => .failed
  | .closed ⟨bs,.eof⟩ => if cap < bs.length then .tooLong else .complete

def path : Branch → List Nat
  | .noneYet => []
  | .waiting => [0,1,2,3,4,5]
  | .failed => [0,1,2,3,4,5,6,7,8,11,23,15,16,17,24]
  | .tooLong => [0,1,2,3,4,5,6,7,8,10,12,13,15,16,17,24]
  | .complete => [0,1,2,3,4,5,6,7,8,10,12,14,17,24]

def endPc : Branch → Nat
  | .noneYet => 0
  | .waiting => 5
  | _ => 24

def result (s : Cursor) : Branch → Option Answer
  | .noneYet | .waiting => none
  | .failed => some (.deny (-502))
  | .tooLong => some (.deny (-413))
  | .complete => some (.pass s.bytes)

theorem compiled (m : Branch) :
    (m = .noneYet ∧ path m = []) ∨
    ∃ tail, path m = 0 :: tail ∧ walk graph 0 tail (endPc m) ∧
      9 ∉ tail ∧ ∀ i ∈ tail, i < 18 ∨ i = 23 ∨ i = 24 := by
  cases m
  · exact .inl ⟨rfl,rfl⟩
  all_goals exact .inr ⟨_,rfl,by decide⟩

theorem agrees (b : Read) :
    result (.closed b) (branch valueCap (.closed b)) = finish b := by
  cases b with
  | mk bs state =>
    cases state <;> by_cases big : valueCap < bs.length <;> simp [result,branch,finish,Cursor.bytes,big]

theorem limit : valueCap = 5 * 1024 * 1024 ∧ valueCap+1 < 2^64 := by decide

theorem length_test {cap s} (v : Cursor.valid cap s) :
    branch cap s = .tooLong ↔ ∃ bs, s = .closed ⟨bs,.eof⟩ ∧ bs.length = cap+1 := by
  cases s with
  | idle | taking => simp [branch]
  | closed b =>
    cases b with
    | mk xs stop =>
      cases stop <;> simp [branch,Cursor.valid] at v ⊢
      omega

theorem growth {cap xs s t} (valid : Cursor.valid cap s)
    (more : check cap s xs = some t) :
    path (branch cap s) <+: path (branch cap t) := by
  induction xs generalizing s with
  | nil => cases more; exact List.prefix_refl _
  | cons x xs ih =>
    obtain ⟨u,h,tail⟩ := Option.bind_eq_some_iff.mp more
    have info := single valid h
    apply List.IsPrefix.trans _ (ih info.1 tail)
    cases s with
    | idle => exact List.nil_prefix
    | closed b => rw [info.2.2 b rfl]; exact List.prefix_refl _
    | taking b bs =>
      have ne : u ≠ .idle := by
        cases x with
        | input p =>
          rcases (transfer valid.1 valid.2 h).2.2 with ⟨_,rfl⟩|rfl <;> simp
        | release => rw [(closure.mp h).2]; simp
        | _ => contradiction
      have m : branch cap u ≠ .noneYet := by
        unfold branch
        split <;> grind
      generalize branch cap u = k at *
      cases k <;> first | contradiction | exact ⟨_,rfl⟩

end HttpBody.Listing
