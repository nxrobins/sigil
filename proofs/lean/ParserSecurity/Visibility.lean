import ParserSecurity.Prefix

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Outside memory can vary independently between runs. Every visible
-- read must be inside the input or the continuous initialized prefix.
theorem available {o xs tick p n} (h : Protected o xs tick)
    (load : tick.action = .load p n) :
    1024 ≤ p ∧ p+n ≤ cursor xs tick.before.arena ∧ (n = 1 ∨ n = 4 ∨ n = 8) := by
  have law := (h.2.2.2.2 (fun _ => 0)).1
  rw [load] at law
  generalize tick.signal = e at law
  cases e <;> simp only [Permit] at law <;> try contradiction
  all_goals simp only [base,cursor] at *; omega

theorem page_equal (xs : Input) (a : Arena) (m n : RAM) {i : Nat}
    (lo : 1024 ≤ i) (hi : i < cursor xs a) :
    page m xs a i = page n xs a i := by
  unfold page
  by_cases h : i < base xs
  · rw [frame _ (.inl h),frame _ (.inl h)]
    have pos : i - 1024 < (xs.map Fin.val).length := by
      rw [List.length_map]
      unfold base at h
      omega
    simp [paint,if_neg (Nat.not_lt.mpr lo),List.getElem?_eq_getElem pos]
  · have pos : i - base xs < a.data.length := by unfold cursor at hi; omega
    simp [paint,h,List.getElem?_eq_getElem pos]

theorem range_equal (xs : Input) (a : Arena) (m n : RAM) {p len : Nat}
    (lo : 1024 ≤ p) (hi : p+len ≤ cursor xs a) :
    slice (page m xs a) p len = slice (page n xs a) p len := by
  apply List.map_congr_left
  intro i hi'
  rw [List.mem_range] at hi'
  exact page_equal xs a m n (by omega) (by omega)

theorem import_allowed {o xs tick i args} (h : Protected o xs tick)
    (op : tick.action = .call i args) (external : i < 8) :
    (i = 0 ∧ args = [1] ∧ tick.signal = .pay) ∨
    ∃ n, i = 4 ∧ args = [n] ∧ (n = 12 ∨ n = 1) ∧ tick.signal = .alloc n := by
  have shape := h.2.2.2.1
  rw [op] at shape
  generalize tick.signal = e at shape ⊢
  cases shape with
  | guest resolved _ => simp [resolve,external] at resolved
  | debit => exact .inl ⟨rfl,rfl,rfl⟩
  | allocate n _ _ => exact .inr ⟨_,rfl,rfl,n,rfl⟩

-- Read the page before each instruction. For calls and stores the actual
-- arguments or written bytes are already present in the Tick.
def fetch (mem : RAM) : Request → List Nat
  | .load p n => slice mem p n
  | _ => []

def observe (xs : Input) (ram : RAM) (tick : Tick) :=
  (tick,fetch (page ram xs tick.before.arena) tick.action)

theorem same_observation {o xs tick} (h : Protected o xs tick) (a b : RAM) :
    observe xs a tick = observe xs b tick := by
  unfold observe
  cases op : tick.action <;> try rfl
  obtain ⟨lo,hi,_⟩ := available h op
  exact congrArg (Prod.mk tick) (range_equal _ _ a b lo hi)

-- Replay the actual sequence against a flat page, updating at the
-- operand address. The observation precedes the update, never vice versa.
def replay (ram : RAM) : List Tick → List (Tick × List Nat)
  | [] => []
  | t::ts => (t,fetch ram t.action) :: replay (Tick.update ram t) ts

theorem loaded {o xs s q ts t} (w : Walk o xs s q ts t)
    (valid : Valid xs s.arena) (ram : RAM) :
    replay (page ram xs s.arena) ts = ts.map (observe xs ram) := by
  induction w with
  | nil => rfl
  | cons step _ ih =>
    rw [replay,List.map_cons]
    change (_,_) :: replay (respond _ _) _ = _ :: _
    dsimp only [commit]
    rw [effect_of_step step valid]
    exact congrArg (List.cons _) (ih (preserve step valid))

theorem untouched {o xs b m q ts s} (h : Enforced o xs b m q ts s)
    (ram : RAM) {i} (out : i < 1024 ∨ cursor xs s.arena ≤ i) :
    ts.foldl Tick.update (page ram xs (fresh xs)) i = ram i := by
  rw [h.applied,page,frame,frame]
  · rw [List.length_map]
    simp only [cursor,base] at out
    omega
  · simp only [cursor,base] at out
    unfold base
    omega

-- Readback is from the folded page even for a nonzero initial filling.
-- Only the last initialized byte or a zero-length slice may escape.
theorem abi {xs : Input} {a : Arena} {w : Nat} {bs : List Nat}
    (ok : ResultLowering.readback xs.length a.data (.scalar w) = some bs) (ram : RAM) :
    let p := w/4294967296
    let n := w%4294967296
    ((n = 0 ∧ p = 1024) ∨ (n = 1 ∧ base xs ≤ p ∧ p+1 = cursor xs a)) ∧
      slice (page ram xs a) p n = bs := by
  unfold ResultLowering.readback at ok
  dsimp only at ok ⊢
  split at ok
  · contradiction
  split at ok
  · rename_i empty
    refine ⟨.inl empty,?_⟩
    rw [← Option.some.inj ok,empty.1]
    rfl
  split at ok
  · rename_i one
    refine ⟨.inr one,?_⟩
    obtain ⟨len,lo,last⟩ := one
    have atEnd : w / 4294967296 = base xs + (a.data.take (w / 4294967296 - base xs)).length := by
      rw [List.length_take]
      unfold base
      omega
    have found := slice_append (paint ram 1024 (xs.map Fin.val)) (base xs)
      (a.data.take (w / 4294967296 - base xs)) (a.data.drop (w / 4294967296 - base xs)) []
    have eq : (a.data.drop (w/4294967296 - base xs)).length = 1 := by
      rw [List.length_drop]
      unfold base
      omega
    rw [List.take_append_drop,List.append_nil,← atEnd,eq] at found
    rw [len,← Option.some.inj ok]
    exact found
  · contradiction

end ParserSecurity
