import RuntimeImports.Combined

namespace RuntimeImports

inductive Width where
  | i32 | i64
  deriving Repr, DecidableEq

structure Signature where
  space : String
  name : String
  args : List Width
  results : List Width
  deriving Repr, DecidableEq

/-- These operations have no implementation in the tool execution model.
    They are linked to trapping callbacks and are never delegated to actors. -/
inductive Blocked where
  | send | ask | spawn | restrict | split | mint
  deriving Repr, DecidableEq

inductive Op where
  | debit | marker | alloc | blocked (op : Blocked)
  deriving Repr, DecidableEq

def ops : List Op :=
  [.debit, .marker, .alloc, .blocked .send, .blocked .ask, .blocked .spawn,
   .blocked .restrict, .blocked .split, .blocked .mint]

open Width

def signature : Op → Signature
  | .debit => ⟨"sigil","fuel_decrement",[i32],[]⟩
  | .marker => ⟨"sigil","fuel_exhausted",[],[]⟩
  | .alloc => ⟨"sigil","alloc",[i32],[i32]⟩
  | .blocked .send => ⟨"sigil","send",[i32,i32,i32,i32],[]⟩
  | .blocked .ask => ⟨"sigil","ask",[i32,i32,i32,i32,i64],[i64]⟩
  | .blocked .spawn => ⟨"sigil","spawn",[i32,i32,i32,i32,i32],[i32]⟩
  | .blocked .restrict => ⟨"sigil","cap_restrict",[i32,i32],[i32]⟩
  | .blocked .split => ⟨"sigil","cap_split",[i32,i64],[i32]⟩
  | .blocked .mint => ⟨"sigil","cap_mint",[],[i32]⟩

def foreign (n : String) (arity : Nat) : Signature :=
  ⟨"ffi",n,List.replicate arity i32,[i64]⟩

inductive Target where
  | internal (op : Op)
  | external (model : SolverHost.Model)
  deriving Repr, DecidableEq

def internal (s : Signature) := ops.find? (fun op => decide (signature op = s))

/-- This index is for offline evidence only. The FFI profiles and the internal
    linker table must remain distinct even when types coincide. -/
def select (solver : Bool) (s : Signature) : Option Target :=
  if s.space = "sigil" then (internal s).map .internal
  else if s = foreign s.name s.args.length then
    (SolverHost.select solver s.space s.name s.args.length).map .external
  else none

theorem exact_internal {s op} : internal s = some op ↔ s = signature op := by
  constructor
  · intro h
    have good := List.find?_some (show ops.find? (fun a => decide (signature a = s)) = some op from h)
    exact (of_decide_eq_true good).symm
  · rintro rfl
    cases op with
    | blocked b => cases b <;> decide +kernel
    | _ => decide +kernel

theorem dispatch {s b op} : select b s = some (.internal op) ↔ s = signature op := by
  unfold select
  have space : (signature op).space = "sigil" := by
    cases op with
    | blocked x => cases x <;> rfl
    | _ => rfl
  split
  · simp [exact_internal]
  · have ne : s ≠ signature op := by rintro rfl; contradiction
    split <;> simp [ne]

theorem classified {s b m} : select b s = some (.external m) ↔
    s = foreign s.name s.args.length ∧
    SolverHost.select b s.space s.name s.args.length = some m := by
  have diff : s = foreign s.name s.args.length → s.space ≠ "sigil" := by
    intro h; rw [h]; exact (by decide : "ffi" ≠ "sigil")
  unfold select
  split
  · next h => simp [show s ≠ foreign s.name s.args.length from fun e => diff e h]
  · split
    · next h => apply Iff.trans _ (and_iff_right h).symm; simp
    · next h => simp only [h,false_and]; simp

theorem gated {s b} : select b s = some (.external .solver) ↔
    s = foreign "z3_check" 2 ∧ b = true := by
  rw [classified,SolverHost.gated]
  constructor
  · rintro ⟨exactType,_,name,n,mode⟩
    exact ⟨by rwa [name,n] at exactType,mode⟩
  · rintro ⟨rfl,rfl⟩; decide +kernel

def inventory (enabled : Bool) :=
  ops.map signature ++
    (HostEffects.inventory.filter fun r => enabled || r.name != "z3_check").map
      (fun r => foreign r.name r.arity)

theorem inventory_ok (b : Bool) :
    (inventory b).length = (if b then 24 else 23) ∧
    ((inventory b).map fun s => (s.space,s.name)).Nodup ∧
    (inventory b).all (fun s => (select b s).isSome) = true := by
  cases b <;> decide +kernel

theorem eligible {b n k m} (hit : SolverHost.select b "ffi" n k = some m) :
    ∃ f, (⟨n,k,f⟩ : HostEffects.Import) ∈ HostEffects.inventory ∧ (b || n != "z3_check") = true := by
  have deny : SolverHost.select false "ffi" "z3_check" k = none := by
    by_cases h : 2 = k
    · subst k; decide +kernel
    · simp [SolverHost.select,HostEffects.classify,HostEffects.inventory,guard,failure,h,Ne.symm h]
  have ok : (b || n != "z3_check") = true := by
    cases b
    · by_cases h : n = "z3_check"
      · subst n; rw [deny] at hit; contradiction
      · simp [h]
    · rfl
  cases eq : HostEffects.classify n k with
  | some f => exact ⟨f,HostEffects.recognized eq,ok⟩
  | none =>
    refine ⟨none,?_,ok⟩
    simp [SolverHost.select,eq,guard,failure] at hit
    (repeat' split at hit) <;> simp_all [HostEffects.inventory]

theorem registered {s b t} (hit : select b s = some t) : s ∈ inventory b := by
  cases t with
  | internal op =>
    rw [dispatch.mp hit]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨op,?_,rfl⟩
    cases op with
    | blocked a => cases a <;> decide
    | _ => decide
  | external m =>
    obtain ⟨spec,h⟩ := classified.mp hit
    apply List.mem_append_right
    apply List.mem_map.mpr
    have name : s.space = "ffi" := by rw [spec]; rfl
    rw [name] at h
    obtain ⟨_,hf,pass⟩ := eligible h
    exact ⟨_,List.mem_filter.mpr ⟨hf,pass⟩,spec.symm⟩

end RuntimeImports
