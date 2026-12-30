import DigestHost.Schedule

namespace DigestHost.Standard

/-- An independent description of admissible intermediate schedules and
    chaining values. The current state is added back once per block. -/
inductive Runs (k : Kind) : State → List Bytes → State → Prop
  | done (s) : Runs k s [] s
  | step {s b rest finish w} (size : b.length = k.block)
      (words : Correct k b w)
      (more : Runs k (add k s ((w.zip (constants k)).foldl (round k) s)) rest finish) :
      Runs k s (b::rest) finish

variable {k : Kind} {s t : State} {bs : List Bytes}

theorem replay (s : State) (ok : ∀ b ∈ bs, b.length = k.block) :
    Runs k s bs (bs.foldl (compress k) s) := by
  induction bs generalizing s with
  | nil => exact .done s
  | cons b rest ih =>
    exact .step (ok _ (by simp)) (scheduled k b) (ih _ (fun x mem => ok _ (by simp [mem])))

theorem final_state (h : Runs k s bs t) : t = bs.foldl (compress k) s := by
  induction h with
  | done => rfl
  | @step s b rest finish w _ words _ ih =>
    rw [unique words (scheduled k b)] at ih
    exact ih

def Answer (k : Kind) (xs out : Bytes) :=
  ∃ last, Runs k (initial k) (message k xs) last ∧ output k last = out

theorem answer {xs out} : Answer k xs out ↔ out = digest k xs := by
  constructor
  · rintro ⟨last,valid,rfl⟩
    rw [final_state valid]
    rfl
  · rintro rfl
    exact ⟨_,replay _ (parsed k xs).2.2,rfl⟩

theorem suffix {xs ys : List Bytes} (h : Runs k s xs t) :
    (xs ++ ys).foldl (compress k) s = ys.foldl (compress k) t := by
  rw [List.foldl_append,final_state h]

theorem limit {xs : Bytes} (ok : xs.length ≤ FileWrite.bodyCap) :
    (message k xs).length ≤ (if k = .sha256 then 81921 else 40961) ∧
    (message k xs).length * k.rounds ≤ (if k = .sha256 then 5242944 else 3276880) := by
  rw [(parsed k xs).2.1]
  unfold FileWrite.bodyCap at ok
  cases k <;> simp [blocks,Kind.block,Kind.octets,Kind.rounds] <;> omega

end DigestHost.Standard
