import HostSources.Session

/- This projection forgets the output payload, seed, source bytes and guest
   memory contents. Inputs, capacities, service outcomes and size are public.
   The schedule is prescribed in advance, independent of all payloads. -/
namespace HostSources.Coupling
open KeyValue (Input Resource)

inductive Matched : Supply → Supply → Prop where
  | same_failure (k) : Matched (.error k) (.error k)
  | same_size (xs ys : Bytes) (len : xs.length = ys.length) :
      Matched (.data xs) (.data ys)

structure Pair where
  arg : Int32
  first : Supply
  second : Supply
  same : Matched first second
  resource : Resource

theorem equal_live {i j a} (yes : Allowed a) (eq : shape i = shape j)
    {u v} (matched : Matched u v) (r) :
    view (draw .live i ⟨u,r⟩ a) = view (draw .live j ⟨v,r⟩ a) := by
  cases matched with
  | same_failure k =>
    rw [entropy_error yes (k:=k) rfl,entropy_error yes (k:=k) rfl]
    simp only [view]
    exact congrArg (fun sh => ([Action.enter true,.request a.toInt.toNat,
      .failed (min k a.toInt.toNat),.reply (-500)],(-500:Int),sh)) eq
  | same_size xs ys len =>
    by_cases good : ys.length = a.toInt.toNat
    · exact secure_view yes eq (len.trans good) good _
    · rw [incomplete yes rfl (len ▸ good : xs.length ≠ a.toInt.toNat),incomplete yes rfl good,len]
      simp only [view]
      exact congrArg (fun sh => ([Action.enter true,.request a.toInt.toNat,
        .failed (min ys.length a.toInt.toNat),.reply (-500)],(-500:Int),sh)) eq

def req (b : Bool) (p : Pair) : Request :=
  (p.arg,⟨if b then p.first else p.second,p.resource⟩)

theorem one_call {g h i j} (same : kind g = kind h) (eq : shape i = shape j) (p : Pair) :
    view (draw g i (req true p).2 p.arg) = view (draw h j (req false p).2 p.arg) := by
  cases g <;> cases h <;> simp only [kind,reduceCtorEq] at same
  all_goals try contradiction
  · rw [denied,denied]
    exact congrArg (fun sh => ([Action.enter false,.reply (-403)],(-403:Int),sh)) eq
  · by_cases ok : Allowed p.arg
    · exact equal_live ok eq p.same _
    · rw [invalid (by simp) ok,invalid (by simp) ok]
      exact congrArg (fun sh => ([Action.enter true,.reply (-400)],(-400:Int),sh)) eq
  · by_cases ok : Allowed p.arg
    · exact fixed_view ok eq _ _ _ _ _
    · rw [invalid (by simp) ok,invalid (by simp) ok]
      exact congrArg (fun sh => ([Action.enter true,.reply (-400)],(-400:Int),sh)) eq

abbrev MetaView := List Action × Int × Nat × Nat × Bool

def sequenceView (g : Generator) (i : Input) : List Request → List MetaView
  | [] => []
  | (a,s) :: bs =>
    let z := draw g i s a
    view z :: sequenceView z.next z.after bs

theorem coupled {g h i j} (same : kind g = kind h) (eq : shape i = shape j) (ps : List Pair) :
    sequenceView g i (ps.map (req true)) = sequenceView h j (ps.map (req false)) := by
  induction ps generalizing g h i j with
  | nil => rfl
  | cons p ps ih =>
    have first := one_call same eq p
    let x := draw g i (req true p).2 p.arg
    let y := draw h j (req false p).2 p.arg
    have next : kind x.next = kind y.next := by
      rw [show kind x.next = kind g from preserved ..,show kind y.next = kind h from preserved ..,same]
    have shapeEq : shape x.after = shape y.after :=
      congrArg (fun m : MetaView => m.2.2) first
    change view x :: sequenceView x.next x.after (ps.map (req true)) =
      view y :: sequenceView y.next y.after (ps.map (req false))
    rw [show view x = view y from first,ih next shapeEq]

def entries (xs : List MetaView) := xs.flatMap (fun item => item.1)

theorem arbitrary_cut {g h i j} (same : kind g = kind h) (eq : shape i = shape j)
    (ps : List Pair) (k) (cut : k <+: entries (sequenceView g i (ps.map (req true)))) :
    k <+: entries (sequenceView h j (ps.map (req false))) ∧
    k.filterMap visible <+: (entries (sequenceView h j (ps.map (req false)))).filterMap visible := by
  rw [← coupled same eq ps]
  exact ⟨cut,cut.filterMap visible⟩

/-- In the captured two-draw tool the first argument is 1. The
    second argument is supplied at entry and never depends on bytes. -/
def metadata (r : Reply) := (r.history.map view,r.code,shape r.memory)

theorem double_view {g h i j} (same : kind g = kind h) (eq : shape i = shape j)
    (first second : Pair) (one : first.arg = 1) (p) :
    (runRandom .next p second.arg i g [(req true first).2,(req true second).2]).map metadata =
    (runRandom .next p second.arg j h [(req false first).2,(req false second).2]).map metadata := by
  have firstEq := one_call same eq first
  rw [one] at firstEq
  let x := draw g i (req true first).2 1
  let y := draw h j (req false first).2 1
  have next : kind x.next = kind y.next :=
    (preserved ..).trans (same.trans (preserved ..).symm)
  have after : shape x.after = shape y.after := congrArg (fun m : MetaView => m.2.2) firstEq
  have secondEq := one_call next after second
  rw [double,double]
  simp only [Option.map,metadata,answer,List.cons_append,List.nil_append,List.map_cons,List.map_nil]
  rw [firstEq]
  exact congrArg (fun m : MetaView =>
    some ([view y,m],m.2.1,m.2.2)) secondEq

end HostSources.Coupling
