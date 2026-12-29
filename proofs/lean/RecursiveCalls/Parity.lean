import RecursiveCalls.Meter
import RecursiveCalls.Reuse

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Function 0 recognizes even bytes. Function 1 recognizes odd bytes.
-- The postcondition uses arithmetic parity independently of either body.
def flag (i x : Nat) := if x % 2 = i then 1 else 0

def chain (i : Nat) : Nat → List Token
  | 0 => []
  | x+1 => .enter (1-i) x :: (chain (1-i) x ++ [.leave (1-i) (flag (1-i) x)])

def answer (i x : Nat) : Answer := ⟨flag i x,chain i x⟩

theorem alternate {i} (hi : i < 2) (x) : flag (1-i) x = flag i (x+1) := by
  unfold flag
  split <;> split <;> omega

theorem chain_size (i x) : (chain i x).length = 2*x ∧ due (chain i x) = x := by
  induction x generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ x ih =>
    obtain ⟨n,d⟩ := ih (1-i)
    simp only [chain,List.length_cons,List.length_append,List.length_nil,due,add_due,n,d]
    exact ⟨by omega,trivial⟩

def code (i : Nat) : Fn :=
  ⟨[0,1,0,0,0,0,0],
   [⟨[.lit 2 0,.bin .eq 1 0 2],.branch 1 1 2 0⟩,
    ⟨[.lit 3 (1-i)],.ret 3⟩,
    ⟨[.lit 6 1,.bin .sub 5 0 6,.call 4 (1-i) 5],.ret 4⟩]⟩

def helperDef (i : Nat) : Definition :=
  ⟨code i,⟨1,(List.range 256).map (answer i)⟩⟩

def parity : Graph := [helperDef 0,helperDef 1]
def ranks : Ranks := [List.range 256,List.range 256]

theorem parity_id {i} (hi : i < 2) : parity[i]? = some (helperDef i) ∧
    ranks[i]? = some (List.range 256) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem parity_rank {i x} (hi : i < 2) (hx : x < 256) :
    rankAt ranks i x = some x := by
  simp [rankAt,(parity_id hi).2,hx]

theorem parity_row {i x} (hx : x < 256) :
    (helperDef i).spec.lookup x = some (answer i x) := by
  simp [Contract.lookup,helperDef,hx]

theorem parity_lookup {i x} (hi : i < 2) (hx : x < 256) :
    lookup parity i x = some (answer i x) := by
  simp only [lookup,(parity_id hi).1,Option.bind_some]
  exact parity_row hx

theorem parity_base {i} (hi : i < 2) : body (code i) 0 = .ret (flag i 0) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem parity_step (i x : Nat) (hx : x+1 < 256) :
    body (code i) (x+1) = .ask (1-i) x Plan.ret := by
  have bound : x+1 < 2^63 := by omega
  simp [body,refs,code,route,actions,evaluate,compute,put,bound,guard]
theorem parity_derivation {i x} (hi : i < 2) (hx : x < 256) :
    Checked (smaller parity ranks x) (body (code i) x) (answer i x) := by
  cases x with
  | zero => rw [parity_base hi]; exact .ret _
  | succ x =>
    rw [parity_step i x hx]
    have next : 1-i < 2 := by omega
    have within : x < 256 := by omega
    have row : smaller parity ranks (x+1) (1-i) x = some (answer (1-i) x) :=
      descent.mpr ⟨⟨x,parity_rank next within,Nat.lt_succ_self _⟩,parity_lookup next within⟩
    have eq : answer i (x+1) = record (1-i) x (answer (1-i) x) ⟨flag (1-i) x,[]⟩ := by
      simp [answer,chain,record,alternate hi]
    rw [eq]
    exact .ask row (.ret _)

theorem parity_checks {i} (hi : i < 2) : nodeOK parity ranks i = true := by
  simp only [nodeOK,(parity_id hi).1,(parity_id hi).2,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,by simp [helperDef]⟩,List.all_eq_true.mpr ?_⟩
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  intro x m
  have hx : x < 256 := by simpa [helperDef] using m
  simp only [rowOK,parity_rank hi hx,checkRow,parity_row hx,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,⟨⟨?_,?_⟩,infer_complete (parity_derivation hi hx)⟩⟩
  · simp [answer,flag]; split <;> decide
  · simp only [answer,(chain_size i x).1]; omega

theorem certified : certify parity ranks = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,List.all_eq_true.mpr fun i m => parity_checks ?_⟩
  exact List.mem_range.mp m

theorem helpers {i x} (hi : i < 2) (hx : x < 256) (s) :
    executeGroup parity 256 i x s = issue (answer i x) s ∧
    runPaid [(code 0).meter,(code 1).meter] parity 256 i x s = issue (answer i x) s := by
  have run := exact_run certified (parity_lookup hi hx) (parity_rank hi hx) hx s
  exact ⟨run,congrFun (congrFun (congrFun (payment certified 256) i) x) s |>.trans run⟩

end RecursiveCalls
