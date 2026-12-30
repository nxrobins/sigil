import Functional.Wasm.Relational

namespace Functional.Wasm.Review

open Catalogue Security Spec

/-- Natural numbers model the indicated unsigned fields. The five digests
    are opaque comparison bytes. The proof uses no hash injectivity: Rust
    separately compares the full frozen source and complete rebuilt record. -/
structure Policy where
  required : Contract
  generation : Nat
  limit : Nat
  ceiling : Nat

def sufficient : Contract → Nat → Nat
  | .echo, _ => 0
  | .firstLine, n => n + 1

def Policy.Valid (p : Policy) : Prop :=
  0 < p.generation ∧ p.generation < 2^64 ∧ p.limit ≤ 4096 ∧
  sufficient p.required p.limit ≤ p.ceiling ∧ p.ceiling < 2^64

def be : Nat → Nat → List UInt8
  | 0, _ => []
  | k+1, n => be k (n / 256) ++ [UInt8.ofNat (n % 256)]

def readBE (bs : List UInt8) : Nat :=
  bs.foldl (fun a x => a * 256 + x.toNat) 0

theorem be_length (k n : Nat) : (be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem be_roundtrip (k n : Nat) (h : n < 256^k) : readBE (be k n) = n := by
  induction k generalizing n with
  | zero => simp at h; exact h.symm
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have step := ih (n/256) (by omega)
    unfold readBE at *
    simp only [be, List.foldl_append, step, List.foldl_cons, List.foldl_nil,
      UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod]
    omega

def label : Contract → UInt8
  | .echo => 1
  | .firstLine => 2

def header (p : Policy) : List UInt8 :=
  [83,73,71,73,76,45,70,67,80,1,label p.required] ++
    be 8 p.generation ++ be 2 p.limit ++ be 8 p.ceiling

theorem header_length (p : Policy) : (header p).length = 29 := by
  simp [header,be_length]

theorem header_unique {p q : Policy} {d e : List UInt8} (hp : p.Valid) (hq : q.Valid)
    (h : header p ++ d = header q ++ e) : p = q ∧ d = e := by
  have equal := List.append_inj h ((header_length _).trans (header_length _).symm)
  refine ⟨?_,equal.2⟩
  have parts := equal.1
  unfold header at parts
  have tail := List.append_inj parts (by simp [be_length])
  have mid := List.append_inj tail.1 (by simp [be_length])
  have head := List.append_inj mid.1 (by simp)
  have ct : p.required = q.required := by
    have same := head.1
    cases hp' : p.required <;> cases hq' : q.required <;> simp [hp',hq',label] at same ⊢
  have round : ∀ k a b, a < 256^k → b < 256^k → be k a = be k b → a = b := by
    intro k a b ha hb he
    exact (be_roundtrip k a ha).symm.trans ((congrArg readBE he).trans (be_roundtrip k b hb))
  have gen := round 8 _ _ hp.2.1 hq.2.1 head.2
  have lim := round 2 p.limit q.limit (by have := hp.2.2.1; omega)
    (by have := hq.2.2.1; omega) mid.2
  have cap := round 8 _ _ hp.2.2.2.2 hq.2.2.2.2 tail.2
  cases p; cases q; simp_all

structure Frozen where
  policy : Policy
  name : List UInt8
  text : List UInt8
  digests : List UInt8

structure Presented where
  name : List UInt8
  text : List UInt8
  companion : List UInt8

def Frozen.original (r : Frozen) : Presented :=
  ⟨r.name,r.text,header r.policy ++ r.digests⟩

def Frozen.Valid (r : Frozen) : Prop := r.policy.Valid ∧ r.digests.length = 160

theorem companion_length {r : Frozen} (h : r.Valid) : r.original.companion.length = 189 := by
  simp [Frozen.original,header_length,h.2]

inductive Decision where
  | grants | inputSize | policy | companion | subject | proceed
deriving DecidableEq

def preflight (r : Frozen) (a : Presented) (n b grants : Nat) : Decision :=
  if grants ≠ 0 then .grants
  else if 4096 < n then .inputSize
  else if r.policy.limit < n ∨ r.policy.ceiling < b ∨ b < sufficient r.policy.required n then .policy
  else if a.companion ≠ r.original.companion then .companion
  else if a.name ≠ r.name ∨ a.text ≠ r.text then .subject
  else .proceed

theorem same_preflight (r : Frozen) (a : Presented) (xs ys : Array UInt8)
    (h : xs.size = ys.size) (b g : Nat) :
    preflight r a xs.size b g = preflight r a ys.size b g := by rw [h]

theorem eligible {r : Frozen} (h : r.Valid) (a : Presented) (n b g : Nat) :
    preflight r a n b g = .proceed ↔
    g = 0 ∧ n ≤ r.policy.limit ∧ sufficient r.policy.required n ≤ b ∧
    b ≤ r.policy.ceiling ∧ a = r.original := by
  have dom := h.1.2.2.1
  cases a
  simp [preflight,Frozen.original]
  grind

theorem whole_domain {r : Frozen} (h : r.Valid) (n : Nat) (le : n ≤ r.policy.limit) :
    preflight r r.original n r.policy.ceiling 0 = .proceed := by
  refine (eligible h _ _ _ _).2 ⟨rfl,le,?_,Nat.le_refl _,rfl⟩
  have funded := h.1.2.2.2.1
  exact Nat.le_trans (by cases r.policy.required <;> simp [sufficient,le]) funded

theorem no_substitution {r t : Frozen} (hr : r.Valid) (ht : t.Valid) (n b g : Nat)
    (h : preflight r t.original n b g = .proceed) : t = r := by
  have e := ((eligible hr _ _ _ _).1 h).2.2.2.2
  have parts := header_unique ht.1 hr.1 (congrArg Presented.companion e)
  cases r; cases t; simp [Frozen.original] at e; simp_all

open Spec.Context Spec.Instantiation

theorem funds {s : Subject} {xs : Array UInt8} {b : Nat}
    (h : sufficient (contract s) xs.size ≤ b) : need s xs ≤ b := by
  cases s with
  | echo => exact Nat.zero_le _
  | line l => exact Nat.le_trans (Nat.succ_le_succ (Pilot.firstLF_bound xs)) h

structure Completion (s : Subject) (w : Sections) (req : Wasm.Request)
    (xs : Array UInt8) (b : Nat) : Prop where
  authority : Authority s w req xs b
  actual : candidate s w req xs b = some (expected s xs b,meterAt s xs b (nWasm xs))
  witness : ∃ n ≤ 2753184, Success s xs b (history s xs b) n
  every : ∃ v, (expected s xs b).pc = .halt (.returned v) ∧
    unpackResult xs v = some (Catalogue.output (contract s) xs) ∧
    (expected s xs b).fuel + Catalogue.cost (contract s) xs = b ∧
    ∀ path n, RunsByRules s xs b path n →
      Halted (staged (body s) xs) (path n) → (path n).phase = .done (.returned v)

theorem completion {s : Subject} {w : Sections} (secure : ModelSecurity s w)
    {req : Wasm.Request} (sel : select req w.inner = some (body s))
    {xs : Array UInt8} (hx : xs.size ≤ 4096) {b : Nat} (hb : b < 2^64)
    (paid : sufficient (contract s) xs.size ≤ b) : Completion s w req xs b := by
  have enough := funds paid
  obtain ⟨actual,auth,witness⟩ := secure.selected req sel xs hx b hb
  have result := auth.model.output
  rw [fulfilled,if_pos enough] at result
  obtain ⟨v,pc,bytes,charge⟩ := result
  refine ⟨auth,actual,witness enough,v,pc,?_,?_,?_⟩
  · cases s <;> exact bytes
  · cases s <;> exact charge
  intro path n hp halted
  obtain ⟨_,_,_,_,_,done⟩ := auth.model.rules.executions path n hp
  rw [(done halted).2]
  generalize expected s xs b = result at pc ⊢
  obtain ⟨ctl,f,tr⟩ := result
  change ctl = _ at pc
  subst ctl
  rfl

/-- The independently checked lowering sections are the same throughout.
    Fresh verification of the full M1 subject and the binding from Rust
    to these six sections remain premises at the launch boundary. -/
structure Covers (c : Contract) (w : Sections) : Prop where
  length : ∀ r : Frozen, r.Valid → r.original.companion.length = 189
  substitution : ∀ r t : Frozen, r.Valid → t.Valid → ∀ n b g,
    preflight r t.original n b g = .proceed → t = r
  low : ∀ r a (xs ys : Array UInt8), xs.size = ys.size → ∀ b g,
    preflight r a xs.size b g = preflight r a ys.size b g
  subject : ∃ s, contract s = c ∧ ModelSecurity s w ∧
    ∀ r : Frozen, r.Valid → r.policy.required = c →
    ∀ xs : Array UInt8,
      (xs.size ≤ r.policy.limit →
        let cold := freshRequest w.inner.data.toList
        let warm := {cold with hit := some ⟨w.inner.data.toList, body s⟩}
        preflight r r.original xs.size r.policy.ceiling 0 = .proceed ∧
        Completion s w cold xs r.policy.ceiling ∧ Completion s w warm xs r.policy.ceiling) ∧
      ∀ a b (req : Wasm.Request), preflight r a xs.size b req.grantCount = .proceed →
        select req w.inner = some (body s) →
        a = r.original ∧ req.grantCount = 0 ∧ Completion s w req xs b

theorem covers {c : Contract} {w : Sections} (ok : matchesContract c w = true) :
    Covers c w := by
  obtain ⟨s,rfl,secure,_⟩ := catalogue_security ok
  refine ⟨fun _ => companion_length,fun _ _ => no_substitution,same_preflight,s,rfl,secure,?_⟩
  intro r hr eq xs
  constructor
  · intro le
    have gate := whole_domain hr _ le
    have paid := ((eligible hr _ _ _ _).1 gate).2.2.1
    rw [eq] at paid
    have hx := Nat.le_trans le hr.1.2.2.1
    have hb := hr.1.2.2.2.2
    exact ⟨gate,completion secure secure.launchable.1.2 hx hb paid,
      completion secure secure.launchable.2.2 hx hb paid⟩
  · intro a b req gate sel
    obtain ⟨grants,len,paid,cap,orig⟩ := (eligible hr _ _ _ _).1 gate
    rw [eq] at paid
    exact ⟨orig,grants,completion secure sel (Nat.le_trans len hr.1.2.2.1)
      (Nat.lt_of_le_of_lt cap hr.1.2.2.2.2) paid⟩

end Functional.Wasm.Review
