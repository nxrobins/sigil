import FileWrite.Input

namespace FileWrite

structure Report where
  journal : Journal
  value : Int
  memory : Bytes
  bump : Nat
  deriving DecidableEq, Repr

/-- Fixed paired images and fixed entry. The operational descriptor is
    compared separately, never used as an installed security profile. -/
def invoke (raw : Image) (i : Input) (reads roots : List Path) (w : World) (ts : List Turn) :
    Option Report := do
  if raw ≠ template then none else
  let (p,b,g) ← arguments 1024 (Int32.ofNat (i.path.length + i.payload.length))
  let j := history ⟨⟨some i.mem,true,p,b⟩,reads,roots⟩ w ts
  let [v] := replies j | none
  let out ← returned g v
  return ⟨j,out,i.mem,i.bump⟩

theorem single (r w ts) :
    ∃ v, replies (history r w ts) = [v] ∧ v ∈ ([0,-400,-403,-404,-413,-500] : List Int) := by
  dsimp only [history]
  cases e : (mediate r w).result with
  | early f => exact ⟨f.code,(refusal _ f false 0 (fun _ => none)).1,List.mem_cons_of_mem _ (fault_code f)⟩
  | reject f => exact ⟨f.code,(refusal _ f true 0 (fun _ => none)).1,List.mem_cons_of_mem _ (fault_code f)⟩
  | transfer o xs =>
    refine ⟨_,(reports _ o xs ts 0).1,?_⟩
    cases (serve o xs ts).status <;> decide

theorem exact_return {i : Input} (valid : i.valid) (reads roots w ts) :
    let j := history (i.request reads roots) w ts
    ∃ v, replies j = [v] ∧ v ∈ ([0,-400,-403,-404,-413,-500] : List Int) ∧
      invoke template i reads roots w ts = some ⟨j,v,i.mem,i.bump⟩ := by
  obtain ⟨g,ha,hr⟩ := frame_args i valid
  obtain ⟨v,hv,ok⟩ := single (i.request reads roots) w ts
  refine ⟨v,hv,ok,?_⟩
  unfold Input.request Input.guest at hv
  simp [invoke,ha,hv,hr,Input.request,Input.guest,-Int32.ofNat_add]

theorem abi {i : Input} (valid : i.valid) {reads roots w ts v}
    (h : replies (history (i.request reads roots) w ts) = [v]) :
    invoke template i reads roots w ts = some
      ⟨history (i.request reads roots) w ts,v,i.mem,i.bump⟩ := by
  obtain ⟨_,hv,_,hr⟩ := exact_return valid reads roots w ts
  rw [(List.cons.inj (hv.symm.trans h)).1] at hr
  exact hr

theorem required_guest {i : Input} (valid : i.valid) (cap : i.payload.length ≤ bodyCap)
    {s o reads roots w ts} (name : String.fromUTF8? (ByteArray.mk i.path.toArray) = some s)
    (lookup : World.parentAndLeaf w s = .found o)
    (root : ∃ p ∈ roots, p <+: o.path)
    (op : w.openUnix o.path = .createdOrTruncated o)
    (progressing : Progressing ts) (files) :
    ∃ j, invoke template i reads roots w ts = some ⟨j,0,i.mem,i.bump⟩ ∧
      observed files j = replaceAt files o i.payload := by
  have au : Authorized (i.request reads roots) w o i.payload :=
    ⟨s,input_decoded i valid cap s name,lookup,root⟩
  obtain ⟨ok,_,postEq⟩ := completes_call au op progressing files
  exact ⟨_,abi valid ok,postEq⟩

end FileWrite
