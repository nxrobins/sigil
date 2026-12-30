import ParserSecurity.Page

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Separate externally checkable conditions from the operand derivation.
-- A load specifies an in-page range and its exact little-endian value.
def Permit (o : Order) (xs : Input) (a : Arena) (ram : RAM) : Request → Signal → Prop
  | .localOp,.quiet => True
  | .call i args,.quiet => 8 ≤ i ∧ ∃ r, resolve o i = some r ∧ args.length = r.sig.args.length
  | .call i args,.pay => i = 0 ∧ args = [1]
  | .call i args,.alloc n => i = 4 ∧ args = [n] ∧ (n = 12 ∨ n = 1) ∧
      cursor xs a = a.bump ∧ a.bump + n ≤ 65536
  | .load p n,.read offset x => 1024 ≤ p ∧ p+n ≤ base xs ∧ n = 1 ∧
      offset = p-1024 ∧ (xs.map Fin.val)[offset]? = some x ∧ slice ram p n = [x]
  | .load p n,.tag x =>
      base xs ≤ p ∧ p+n ≤ cursor xs a ∧ n = 4 ∧ unpack (slice ram p n) = x
  | .load p n,.field x =>
      base xs ≤ p ∧ p+n ≤ cursor xs a ∧ n = 8 ∧ unpack (slice ram p n) = x
  | .store p data,e => p = cursor xs a ∧ p + data.length ≤ a.bump ∧
      (data.length = 1 ∨ data.length = 4 ∨ data.length = 8) ∧
      data = writes e ∧ ∀ x ∈ data, x < 256
  | _,_ => False

theorem byte_range (n x : Nat) : ∀ b ∈ little n x, b < 256 := by
  induction n generalizing x with
  | zero => simp [little]
  | succ n ih =>
    simp only [little,List.forall_mem_cons]
    exact ⟨Nat.mod_lt _ (by decide),ih _⟩

theorem permitted {o xs a r e} (auth : Source o xs a r e)
    (loc : Located (base xs) a) (ram : RAM) : Permit o xs a (page ram xs a) r e := by
  have ptr : a.ptr = base xs + a.prior.length := loc
  cases auth with
  | silent => trivial
  | guest h args =>
    refine ⟨?_,_,h,args⟩
    unfold resolve at h
    split at h <;> first | contradiction | omega
  | debit => exact ⟨rfl,rfl⟩
  | allocate n full bound =>
    exact ⟨rfl,rfl,n,(initialized_bytes loc).2 full,bound⟩
  | input lo lookup =>
    obtain ⟨hi,eq⟩ := input_byte ram a lo lookup
    exact ⟨lo,hi,rfl,rfl,by simp [lookup],eq⟩
  | tag full value =>
    refine ⟨by omega,?_,rfl,by rw [(record_bytes ram loc full).1,value]⟩
    simp [cursor,Arena.data,full,Slot.data,bytes,little_width,ptr,Nat.add_assoc]
  | field full value =>
    refine ⟨by omega,?_,rfl,by rw [(record_bytes ram loc full).2,value]⟩
    simp [cursor,Arena.data,full,Slot.data,bytes,little_width,ptr,Nat.add_assoc]
  | putTag slot _ =>
    refine ⟨?_,?_,.inr (.inl (little_width ..)),rfl,byte_range _ _⟩
    all_goals simp [cursor,Arena.data,slot,Slot.data,Arena.bump,Slot.width,little_width,ptr]
  | putField slot _ =>
    refine ⟨?_,?_,.inr (.inr (little_width ..)),rfl,byte_range _ _⟩
    all_goals simp [cursor,Arena.data,slot,Slot.data,Arena.bump,Slot.width,little_width,ptr,
      Nat.add_assoc]
  | write slot small =>
    refine ⟨?_,?_,.inl rfl,rfl,by simpa using small⟩
    all_goals simp [cursor,Arena.data,slot,Slot.data,Arena.bump,Slot.width,ptr]

structure Valid (xs : Input) (a : Arena) : Prop where
  located : Located (base xs) a
  withinPage : a.bump ≤ 65536
  initialized : cursor xs a ≤ a.bump

theorem initial {xs : Input} (small : xs.length ≤ 4096) : Valid xs (fresh xs) := by
  exact ⟨rfl,by change 1024 + xs.length + 0 ≤ _; omega, Nat.le_refl _⟩

theorem preserve {o v xs s e t} (step : Step o v xs s e t) (valid : Valid xs s.arena) :
    Valid xs t.arena := by
  have place := step.position valid.located
  refine ⟨place,?_,(initialized_bytes place).1⟩
  rw [step.updates.2]
  have bound := valid.withinPage
  have src := source step
  generalize request s = r at src
  cases src <;> first | exact bound | assumption

-- Every actual store changes only the requested bytes. In particular,
-- reservation alone cannot initialize a byte or overwrite the input.
theorem confined {o v xs s e t} (step : Step o v xs s e t) (valid : Valid xs s.arena)
    (ram : RAM) (i : Nat) (out : ∀ p data, request s = .store p data →
      i < p ∨ p + data.length ≤ i) :
    page ram xs t.arena i = page ram xs s.arena i := by
  rw [page_update step]
  apply frame
  have ok := permitted (source step) valid.located ram
  have src := source step
  generalize request s = r at src out ok
  cases src <;> first
    | rw [← ok.1]; exact out _ _ rfl
    | simp [writes]; omega

-- A denied instruction is an actual import with the original operands.
-- The proposed next state is never committed.
theorem refusal {o v xs s e t b m} (step : Step o v xs s e t) (no : ¬afford b m e) :
    (request s = .call 0 [1] ∧ e = .pay ∧ b = 0) ∨
    ∃ n, request s = .call 4 [n] ∧ e = .alloc n ∧ (n = 1 ∨ n = 12) ∧ m < n := by
  have src := source step
  generalize request s = r at src ⊢
  cases src <;> simp [afford,credits,reservation] at no ⊢ <;> omega

end ParserSecurity
