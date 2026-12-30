import RuntimeImports.Contract

namespace RuntimeImports

/-- An offline frame for any authority representation. The tool-only
    operations use neither grant contents nor a payload value to choose
    their next action. The histories and errors may contain private data. -/
structure Frame (α : Type) where
  grants : α
  state : State
  bytes : Cells

def applyAll {α : Type} (s : Frame α) : List Event → Frame α
  | [] => s
  | e::es => applyAll ⟨s.grants,e.next s.state,carry s.state.heap s.bytes⟩ es

theorem isolation {α} (s : Frame α) (es : List Event) :
    let t := applyAll s es
    t.grants = s.grants ∧ t.state = post s.state es ∧
    s.state.heap.size ≤ t.state.heap.size ∧
    (∀ i, i < s.state.heap.size → t.bytes i = s.bytes i) ∧
    (∀ i, s.state.heap.size ≤ i → i < t.state.heap.size → t.bytes i = 0) := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ => rfl,fun _ a b => False.elim ((Nat.not_lt.mpr a) b)⟩
  | cons e es ih =>
    have h := ih ⟨s.grants,e.next s.state,carry s.state.heap s.bytes⟩
    have mono : s.state.heap.size ≤ (e.next s.state).heap.size := by
      cases e <;> simp [Event.next,Route.commit]
    refine ⟨h.1,h.2.1,Nat.le_trans mono h.2.2.1,?_,?_⟩
    · intro i small
      exact (h.2.2.2.1 i (Nat.lt_of_lt_of_le small mono)).trans (if_pos small)
    · intro i lo hi
      by_cases earlier : i < (e.next s.state).heap.size
      · exact (h.2.2.2.1 i earlier).trans (if_neg (Nat.not_lt.mpr lo))
      · exact h.2.2.2.2 i (Nat.le_of_not_lt earlier) hi

theorem authority {α} (s : Frame α) {l qs es}
    (setup : s.state.valid l) (pre : es <+: run l s.state qs) :
    (applyAll s es).grants = s.grants ∧
    (applyAll s es).state.fuel + spent es = s.state.fuel ∧
    (∀ i, i < s.state.heap.size → (applyAll s es).bytes i = s.bytes i) :=
  ⟨(isolation s es).1,by rw [(isolation s es).2.1]; exact (prefixes setup pre).2.1,
    (isolation s es).2.2.2.1⟩

def payment (h : Heap) (n l : Nat) : Call :=
  ⟨true,.entry,n,l,⟨h,n⟩,.debit 1,false⟩

theorem paid {h n l} (setup : Ready (payment h n l)) (positive : 0 < n) :
    let r := expected (payment h n l)
    verify canonical (payment h n l) r = true ∧
    r.final.state = ⟨h,n-1⟩ ∧ r.result = .done none ∧
    Listing.frame 0 r.path = SolverHost.Listing.charge true := by
  have ok := valid setup
  obtain ⟨hit,postState⟩ := exact_debit l (State.mk h n) 1 (by decide) (show 1 ≤ n from positive)
  refine ⟨ok,(bound ok).2.2.2.1.trans postState,?_⟩
  simp only [expected,payment,hit]
  exact ⟨rfl,rfl⟩

theorem unpaid {h l} (setup : Ready (payment h 0 l)) (c o) :
    let r := expected (payment h 0 l)
    verify canonical (payment h 0 l) r = true ∧
    r.final.state = ⟨h,0⟩ ∧ r.result = .outOfFuel 0 ∧
    Listing.frame 0 r.path = SolverHost.Listing.charge false ∧
    SolverHost.invoke SolverHost.template c 0 o = none :=
  ⟨valid setup,rfl,rfl,rfl,(SolverHost.no_work (p:=SolverHost.canonical)
    (f:=⟨false,false⟩) (e:=SolverHost.expected c 0 ⟨false,false⟩ .denied) (.inl rfl)).1⟩

open SolverHost.CNF (wire Formula)

/-- The charged solver wrapper has exactly the balance and path used
    by the internal debit. The supplied observation remains explicit. -/
theorem together {g q tail n h l} (grant : g ≠ 0) (bound : g ≤ 256)
    (size : (wire q).length ≤ SolverHost.cap) (positive : 0 < n) (ne : q ≠ [])
    (heap : h = Heap.mk (1024+(wire q).length) (1024+(wire q).length+tail.length))
    (ready : Ready (payment h n l)) (f : SolverHost.Filter) :
    let c := SolverHost.fresh g (wire q) tail
    let o := Combined.observation q
    let r := expected (payment h n l)
    verify canonical (payment h n l) r = true ∧
    r.final.state.heap = ⟨c.input.bump,c.input.memory.length⟩ ∧
    ∃ cert e z, SolverHost.certify SolverHost.canonical c n o f e q cert = some z ∧
      e.remaining = r.final.state.fuel ∧ e.blocks.fuel = Listing.frame 0 r.path ∧
      SolverHost.invoke SolverHost.template c n o = some (⟨c.input,z⟩,e.remaining) ∧
      DirectoryHost.exposure ⟨c.input,z⟩ = .ok (if Independent.truthTable q then [0] else []) := by
  obtain ⟨ok,balance,_,path⟩ := paid ready positive
  obtain ⟨cert,e,z,yes,_,left,guest,bytes⟩ :=
    Combined.exposed (tail:=tail) grant bound size positive ne f
  refine ⟨ok,?_,cert,e,z,yes,?_,?_,guest,bytes⟩
  · rw [balance]
    simp only [SolverHost.fresh,List.length_append,SolverHost.offset,heap]
  · rw [balance]; change e.remaining = n-1;omega
  · rw [path,(SolverHost.verified.mp (SolverHost.certified.mp yes).1).2.2.1];rfl

end RuntimeImports
