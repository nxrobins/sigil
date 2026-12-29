import ResultCarrier.Semantics

namespace ResultCarrier
open Fallible
open ResultWasm (eligible Simulation publish pending)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def compiler := "sha256:2a70ecf5dd6c5bce60b0a93e7036a9d9c657d9a8586bc3d09e196cb91018d7c0"

-- The v9 offsets and full records are checked during extraction. The
-- four retained codes also invalidate the dependency on constructor syntax.
def accepts (o m) (id : String) (owner t d codes savedCodes : List Nat) rows raw saved :=
  decide (id = compiler ∧ owner = ownerRow o m ∧
    t = typed o m ∧ d = typed o m ∧ codes = syntaxCodes m ∧ savedCodes = codes) &&
    eligible o rows raw saved

theorem exact_subject {o m id owner t d codes prev rows raw saved} :
    accepts o m id owner t d codes prev rows raw saved = true ↔
    (id = compiler ∧ owner = ownerRow o m ∧ t = typed o m ∧ d = typed o m ∧
     codes = syntaxCodes m ∧ prev = codes) ∧
    rows = image o .aligned ∧ raw = ResultWasm.encode o .aligned ∧
    saved = dependencies o .aligned := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,ResultWasm.eligible_iff]

theorem stale {o m n id owner t d codes rows raw saved} (changed : m ≠ n) :
    accepts o m id owner t d codes (syntaxCodes n) rows raw saved = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨_,_,_,_,now,prior⟩,_⟩ := exact_subject.mp h
  exact changed (syntax_injective (prior.trans now).symm)

theorem translated {o m id owner t d codes prev rows raw saved}
    (h : accepts o m id owner t d codes prev rows raw saved = true) :
    translate o m t = rows[0]? ∧ translate o m d = rows[1]? ∧
      rows[0]? = some (typedWords o) ∧ rows[1]? = some (typedWords o) := by
  obtain ⟨⟨_,_,a,b,_,_⟩,eq,_⟩ := exact_subject.mp h
  rw [eq,translation,translation,if_pos a,if_pos b]
  exact ⟨rfl,rfl,rfl,rfl⟩

def Result (o m rows xs b spaceLeft) :=
  ∃ t, Simulation o .aligned xs b spaceLeft t ∧
    (∀ s, denote o rows s xs = some (encodeAnswer xs (interpret m xs))) ∧
    publish xs t (pending .aligned xs b spaceLeft) =
      if (classify xs).credits ≤ b ∧ ResultLowering.need xs ≤ spaceLeft
      then some (requested xs) else none

theorem contract {o m id owner t d codes prev rows raw saved}
    (h : accepts o m id owner t d codes prev rows raw saved = true)
    (xs : Input) (lim : xs.length ≤ 4096) (b spaceLeft : Nat) :
    Result o m rows xs b spaceLeft := by
  unfold Result
  rw [same_trace]
  exact ResultWasm.contract (Bool.and_eq_true_iff.mp h).2 xs lim b spaceLeft

-- Local counterexample at the last constructor. Check the actual A2
-- operand slice after the two successful propagations. The older variant
-- reserves the third record and writes its tag before paying for identity.
def segment (o : Order) (row : List Nat) :=
  (row.drop (if o = .libraryFirst then 188 else 170)).take 37

def eager (o : Order) :=
  let i := if o = .libraryFirst then 1 else 3
  [14,1,15,6,12,4,0,7,1,16,6,0,7,3,14,1,9,10,i,1,2,0,11,10,3,9,10,11,2,8,9,4,16,6,4,8,0]

def delayed (o : Order) :=
  let i := if o = .libraryFirst then 1 else 3
  [14,1,9,9,i,1,2,0,10,10,3,8,9,10,2,7,8,4,1,11,1,14,1,15,6,12,8,16,6,0,11,1,16,6,4,7,0]

theorem aligned_segment (o) :
    segment o (airWords o .a2 (tests .aligned)) = delayed o := by
  cases o <;> decide +kernel

theorem reject_eager {o m id owner t d codes prev rows raw saved row}
    (observed : rows[4]? = some row) (early : segment o row = eager o) :
    accepts o m id owner t d codes prev rows raw saved = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [(exact_subject.mp h).2.1] at observed
  have eq : airWords o .a2 (tests .aligned) = row := Option.some.inj observed
  rw [← eq,aligned_segment] at early
  have bad : delayed o ≠ eager o := by cases o <;> decide +kernel
  contradiction

-- Only the one-credit residual cut is needed to distinguish these two
-- instruction sequences. Pure local operations have no effect on this cut.
inductive Action where
  | pay (site : Site) | reserve | tag | field
  deriving DecidableEq

inductive Failure where
  | unpaid (site : Site) | noSpace
  deriving DecidableEq

def cut : List Action → Nat → Nat → List Nat → Option Failure × List Nat
  | [],_,_,written => (none,written)
  | .pay s::_,0,_,written => (some (.unpaid s),written)
  | .pay _::tail,b+1,n,written => cut tail b n written
  | .reserve::tail,b,n,written =>
    if 12 ≤ n then cut tail b (n-12) written else (some .noSpace,written)
  | .tag::tail,b,n,written => cut tail b n (written ++ little 4 1)
  | .field::tail,b,n,written => cut tail b n (written ++ little 8 52)

def residual (o : Order) (row : List Nat) (n : Nat) :=
  if segment o row = eager o then
    some (cut [.pay .record,.reserve,.tag,.pay .identity,.field] 1 n [])
  else if segment o row = delayed o then
    some (cut [.pay .identity,.pay .record,.reserve,.tag,.field] 1 n [])
  else none

def firstTwo := enter 53 50 ++ (ascii.run 0 53).trace ++ [.tag 1,.field 5] ++
  (ascii.run 12 50).trace ++ [.tag 1,.field 2]

theorem boundary {o row} (early : segment o row = eager o) :
    fuel firstTwo = 5 ∧ size firstTwo = 24 ∧
    (typedPair ascii 10 53 50).result = .pass 52 ∧
    residual o row 0 = some (some .noSpace,[]) ∧
    residual o row 12 = some (some (.unpaid .identity),[1,0,0,0]) ∧
    ∀ n, residual o (airWords o .a2 (tests .aligned)) n =
      some (some (.unpaid .record),[]) := by
  have bad : delayed o ≠ eager o := by cases o <;> decide +kernel
  simp only [residual,early,aligned_segment,if_neg bad]
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

end ResultCarrier
