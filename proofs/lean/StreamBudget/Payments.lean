import StreamBudget.Chunk

namespace StreamBudget.Payments
open RuntimeImports

def unit : Chain.Input := ⟨.entry,.debit 1,false⟩
def plan (n : Nat) := List.replicate n unit
def config (b : Nat) : Chain.Config := ⟨true,65536,b⟩
def start (xs : StreamLine.Bytes) (b : Nat) : State := ⟨⟨1024+xs.length,65536⟩,b⟩

def log (n b : Nat) :=
  List.replicate (min n b) (Event.paid 1) ++ if n ≤ b then [] else [.exhausted]

theorem steps (k s n) :
    Chain.effects (Chain.build k s (plan n)) = log n s.fuel := by
  induction n generalizing s with
  | zero => simp [plan,log,Chain.effects,Chain.build]
  | succ n ih =>
    obtain ⟨h,b⟩ := s
    cases b with
    | zero => simp [plan,List.replicate_succ,log,Chain.build,unit,Chain.effects,
        expected,Chain.call,step,Event.ok]
    | succ b =>
      have next := exact_debit k.limit (State.mk h (b+1)) 1 (by decide) (by simp)
      rw [show plan (n+1) = unit :: plan n from List.replicate_succ]
      change step k.limit ⟨h,b+1⟩ (.debit 1) ::
        Chain.effects (if (step k.limit ⟨h,b+1⟩ (.debit 1)).ok then
          Chain.build k (after k.limit ⟨h,b+1⟩ (.debit 1)) (plan n) else []) = _
      rw [next.1,next.2,if_pos (by rfl),ih]
      simp [log,List.replicate_succ]

theorem balance (h b n) :
    post ⟨h,b⟩ (log n b) = ⟨h,b-n⟩ ∧ spent (log n b) = min n b := by
  induction n generalizing b with
  | zero => simp [log,post,spent]
  | succ n ih =>
    cases b with
    | zero => simp [log,post,spent,Event.cost,Event.next]
    | succ b =>
      have eq : log (n+1) (b+1) = .paid 1 :: log n b := by
        simp [log,List.replicate_succ]
      simp [eq,post,spent,Event.next,Event.cost,ih b,Nat.add_comm]

theorem host (k : Chain.Config) (h n b) :
    Probe.invoke k.limit k.budget ⟨h,b⟩ (Chain.plan (plan n)) =
      if n ≤ b then [0,Int.ofNat (k.budget - (b-n))] else [1,Int.ofNat k.budget] := by
  induction n generalizing b with
  | zero => simp [plan,Chain.plan,Probe.invoke]
  | succ n ih =>
    cases b with
    | zero => simp [plan,List.replicate_succ,Chain.plan,unit,Probe.invoke,step,reply,Event.ok]
    | succ b =>
      rw [show plan (n+1) = unit :: plan n from List.replicate_succ]
      change Probe.invoke _ _ _ ((Stage.entry,Request.debit 1) :: Chain.plan (plan n)) = _
      rw [Probe.invoke,(exact_debit k.limit ⟨h,b+1⟩ 1 (by decide) (by simp)).1]
      simp [reply,Event.ok,Event.next,ih b]

variable {xs : StreamLine.Bytes} {b : Nat}

theorem setup (small : xs.length ≤ 4096) (word : b < 2^64) :
    Chain.setup (config b) (start xs b) := by
  simp only [Chain.setup,config,Chain.call,Ready,State.valid,Heap.fits,start,CsvRead.word,ceiling]
  omega

theorem connected (small : xs.length ≤ 4096) (word : b < 2^64) :
    let z := predict xs b
    let s := start xs b
    let k := config b
    let xs' := plan (demand xs)
    ∃ rs, Chain.accept RuntimeImports.Witness.subject k s xs' rs = true ∧
      rs.length = z.attempts ∧ spent (Chain.effects rs) = z.paid ∧
      post s (Chain.effects rs) = ⟨s.heap,z.remaining⟩ ∧
      Probe.invoke 65536 b s (Chain.plan xs') = [if z.answer.isSome then 0 else 1,Int.ofNat z.paid] := by
  have ok := setup small word
  let rs := Chain.build (config b) (start xs b) (plan (demand xs))
  have hs : Chain.effects rs = log (demand xs) b := steps ..
  have len := congrArg List.length hs
  simp only [Chain.effects,List.length_map] at len
  have ⟨last,paid⟩ := balance (start xs b).heap b (demand xs)
  have h := host (config b) (start xs b).heap (demand xs) b
  refine ⟨rs,Chain.exact.mpr ⟨RuntimeImports.Witness.same,ok,rfl⟩,?_⟩
  simp only [start,config] at last h
  rw [hs,len,paid]
  simp only [start]
  rw [last,h]
  by_cases yes : demand xs ≤ b
  · simp [predict,yes,log,Nat.min_eq_left yes]
    omega
  · have le := Nat.le_of_lt (Nat.lt_of_not_ge yes)
    simp [predict,yes,log,Nat.min_eq_right le,Nat.sub_eq_zero_of_le le]

end StreamBudget.Payments
