import HostSources.Delivery

namespace HostSources
open KeyValue (Input Resource output pack grow paste)

inductive Trace where
  | entry (allowed : Bool)
  | exit (raw : Int) (size : Nat)
  deriving DecidableEq, Repr

def visible : Action → Option Trace
  | .enter b => some (.entry b)
  | .exit code n => some (.exit code n)
  | _ => none

/-- Internal journal metadata and raw return. Intentionally excludes
    guest payload, seed, private buffers and the next generator value. -/
def view (y : Result) := (y.log,y.code,y.after.bump,y.after.memory.length,y.after.exports)

theorem counted (i n s) :
    (stages i n s).filterMap visible =
      if s = .delivered then [.exit (pack i.bump n) n] else [] := by
  cases s <;> simp [stages,visible] <;> split <;> rfl

local instance (i r xs) : Decidable (KeyValue.Enough i r xs) := by unfold KeyValue.Enough; infer_instance

theorem report (g i r xs) :
    let got := deliver g i r xs
    got.log.filterMap visible =
      if i.exports = true ∧ KeyValue.Enough i r xs then [Trace.exit got.code xs.length] else [] := by
  rw [deliver]; split
  · rename_i yes
    by_cases ok : KeyValue.Enough i r xs
    · rw [KeyValue.delivered ok]
      simp [counted,visible,yes,ok]
    · have fail := mt (KeyValue.output_ok ..).mp ok
      simp [counted,visible,fail,ok]
  · rename_i no; simp [no,record,failure,visible]

theorem same_space {i j : Input} (ptr : i.bump = j.bump) (size : i.memory.length = j.memory.length)
    (r n) : KeyValue.Space i r (i.bump+n) ↔ KeyValue.Space j r (j.bump+n) := by
  simp only [KeyValue.Space,ptr,size]

theorem stages_eq {i j : Input} (ptr : i.bump = j.bump)
    (size : i.memory.length = j.memory.length) (n s) :
    stages i n s = stages j n s := by simp only [stages,ptr,size]

theorem pasted_size (i : Input) (xs : Bytes) :
    (paste (grow i (i.bump + xs.length)) i.bump xs).length =
      KeyValue.capacity i.memory.length (i.bump+xs.length) := by
  have := (KeyValue.rounded i.memory.length (i.bump+xs.length)).2.1
  rw [paste,List.length_append,List.length_append,List.length_take,List.length_drop,KeyValue.grown]
  omega

def shape (i : Input) := (i.bump,i.memory.length,i.exports)

theorem delivery_shape {i j xs ys} (matchInput : shape i = shape j) (len : xs.length = ys.length)
    (g h r pre) :
    view (record pre (deliver g i r xs)) = view (record pre (deliver h j r ys)) := by
  simp only [shape,Prod.mk.injEq] at matchInput
  obtain ⟨p,n,e⟩ := matchInput
  have space := same_space p n r ys.length
  simp only [view,record,deliver]
  rw [e]
  split
  · simp only [output,len,space]
    split
    · simp only [stages_eq p n,p,n,e]
    split
    · simp only [stages_eq p n,p,n,e]
    split
    · simp only [stages_eq p n,KeyValue.grown,p,n,e]
    split
    · simp only [stages_eq p n,KeyValue.grown,p,n,e]
    have same : (paste (grow i (i.bump + ys.length)) i.bump xs).length =
        (paste (grow j (j.bump + ys.length)) j.bump ys).length := by
      have a := pasted_size i xs
      rw [len] at a
      rw [a,pasted_size,p,n]
    rw [p] at same
    simp only [same,stages_eq p n,p,e]
  · simp only [failure,p,n,e]

theorem fixed_view {i j a} (ok : Allowed a) (same : shape i = shape j)
    (x y r u v) :
    view (draw (.fixed x) i ⟨u,r⟩ a) = view (draw (.fixed y) j ⟨v,r⟩ a) := by
  rw [fixed ok,fixed ok]
  exact delivery_shape same (by rw [exact_length,exact_length]) _ _ _ _

theorem secure_view {a i j xs ys} (ok : Allowed a) (same : shape i = shape j)
    (x : xs.length = a.toInt.toNat) (y : ys.length = a.toInt.toNat) (r) :
    view (draw .live i ⟨.data xs,r⟩ a) = view (draw .live j ⟨.data ys,r⟩ a) := by
  rw [secure ok rfl x,secure ok rfl y,← y.trans x.symm]
  exact delivery_shape same (x.trans y.symm) _ _ _ _

theorem log_prefix {a b} (same : view a = view b) (j) (p : j <+: a.log) :
    j <+: b.log ∧ j.filterMap visible <+: b.log.filterMap visible := by
  have eq : a.log = b.log := congrArg Prod.fst same
  rw [← eq]
  exact ⟨p,p.filterMap visible⟩

end HostSources
