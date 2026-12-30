import Fallible.Carrier

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Pure, copyable scalar projections. The bound variable may appear more
-- than once. Neither equal parameter types nor equal arity determines
-- which argument a specialization must return.
inductive Scalar where
  | word | flag
  deriving DecidableEq

inductive Param where
  | bound | fixed (t : Scalar)
  deriving DecidableEq

def Param.subst (τ : Scalar) : Param → Scalar
  | .bound => τ
  | .fixed t => t

structure Template where
  params : List Param
  index : Nat
  deriving DecidableEq

structure Instance where
  params : List Scalar
  ret : Scalar
  localId : Nat
  deriving DecidableEq

def accepts (p : Template) (τ : Scalar) (c : Instance) : Bool :=
  decide (p.params[p.index]? = some .bound ∧
          c.params = p.params.map (Param.subst τ) ∧
          c.ret = τ ∧ c.localId = p.index)

def within (t : Scalar) (x : Nat) : Prop :=
  match t with
  | .word => x < 2^64
  | .flag => x < 2

def conform (params : List Scalar) (args : List Nat) : Prop :=
  args.length = params.length ∧
    ∀ (i : Nat) t, params[i]? = some t → ∃ v, args[i]? = some v ∧ within t v

def invoke (c : Instance) (args : List Nat) (frame : σ) :=
  args[c.localId]?.map fun v => (v,frame)

theorem instantiate {p τ c} (h : accepts p τ c = true)
    (args : List Nat) (frame : σ) (pre : conform c.params args) :
    c.ret = τ ∧ ∃ v, args[p.index]? = some v ∧ within τ v ∧
      invoke c args frame = some (v,frame) := by
  obtain ⟨arg, ps, ret, ix⟩ := of_decide_eq_true h
  have atIndex : c.params[p.index]? = some τ := by
    simp [ps, List.getElem?_map, arg, Param.subst]
  obtain ⟨v,hv,b⟩ := pre.2 _ _ atIndex
  exact ⟨ret,v,hv,b,by simp [invoke,ix,hv]⟩

def polyId : Template := ⟨[.bound],0⟩
def wordId : Instance := ⟨[.word],.word,0⟩

theorem specializes : accepts polyId .word wordId = true := by decide

theorem copy_word {x : Nat} (bound : x < 2^64) (frame : σ) :
    invoke wordId [x] frame = some (x,frame) := by
  have pre : conform wordId.params [x] := by
    refine ⟨rfl,?_⟩
    intro i t h
    cases i with
    | zero =>
      have : t = .word := (Option.some.inj h).symm
      subst t
      exact ⟨x,rfl,bound⟩
    | succ i => simp [wordId] at h
  obtain ⟨_,v,hv,_,ok⟩ := instantiate specializes [x] frame pre
  have : x = v := Option.some.inj hv
  exact this.symm ▸ ok

-- The dependency key records the actual calling convention, contract
-- versions and exact ordered input rows, including module ownership.
abbrev Rows := List (List Nat)

structure Dependencies where
  subject : Rows
  generic : Template
  specific : Instance
  wire : Layout
  digitRevision : Nat
  pairRevision : Nat
  entryRevision : Nat
  deriving DecidableEq

def reusable (saved fresh : Dependencies) :=
  decide (saved = fresh) && accepts fresh.generic .word fresh.specific &&
    valid .result .result fresh.wire

theorem same_dependencies {s f} (h : reusable s f = true) :
    s = f ∧ accepts f.generic .word f.specific = true ∧ Preserves .result .result f.wire := by
  simpa [reusable,and_assoc,layout_iff] using h

theorem edited {s f} (h : s ≠ f) : reusable s f = false := by simp [reusable,h]

end Fallible
