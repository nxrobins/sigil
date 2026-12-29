import RuntimeImports.Listing

namespace RuntimeImports.Listing

inductive Change where
  | debit | flag | grown | publish | finish
  deriving Repr, DecidableEq

/-- A completed call block includes the callee's normal return, before
    the caller inspects its Result. Project growth and assignment there,
    using the observed success of each call separately. An unfinished
    engine operation lies outside this completed-block projection. -/
def changes (sh : Shape) : PC → List Change
  | (0,11) => [.debit]
  | (0,8) => [.flag]
  | (12,10) =>
      match sh with
      | .alloc (.reserved true) | .alloc (.refused true) => [.grown]
      | _ => []
  | (11,13) =>
      match sh with
      | .alloc (.reserved _) => [.publish]
      | _ => []
  | (0,13) | (1,1) | (2,18) | (3,2) | (4,2) | (5,2) | (6,2) | (7,2) | (8,2) => [.finish]
  | _ => []

def mutations : Shape → List Change
  | .paid => [.debit]
  | .exhausted => [.flag]
  | .alloc (.refused true) => [.grown]
  | .alloc (.reserved false) => [.publish]
  | .alloc (.reserved true) => [.grown,.publish]
  | _ => []

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem projection (other sh) :
    let path := schedule other sh
    path.dropLast.flatMap (changes sh) = mutations sh ∧
    path.flatMap (changes sh) = mutations sh ++ [.finish] ∧ Change.finish ∉ mutations sh := by
  cases sh with
  | blocked b => cases b <;> cases other <;> decide +kernel
  | alloc x => cases x <;> cases other <;> first | decide +kernel | rename_i b; cases b <;> decide +kernel
  | _ => decide +revert +kernel

theorem pending {cut other sh} (pre : cut <+: schedule other sh) (ne : cut ≠ schedule other sh) :
    cut.flatMap (changes sh) <+: mutations sh ∧ Change.finish ∉ cut.flatMap (changes sh) := by
  have smaller := Nat.lt_of_le_of_ne pre.length_le (mt pre.eq_of_length ne)
  obtain ⟨rest,eq⟩ := pre
  have long : rest ≠ [] := by rintro rfl; simp [← eq] at smaller
  have sub : cut.flatMap (changes sh) <+: mutations sh := by
    rw [← (projection other sh).1,← eq,List.dropLast_append_of_ne_nil long,List.flatMap_append]
    exact List.prefix_append _ _
  exact ⟨sub,fun hit => (projection other sh).2.2 (sub.subset hit)⟩

structure Store where
  state : State
  exhausted : Bool
  deriving Repr, DecidableEq

def update (event : Event) (s : Store) : Change → Store
  | .debit => {s with state := event.next s.state}
  | .flag => {s with exhausted := true}
  | .grown =>
      match event with
      | .allocation r _ => {s with state.heap.size := s.state.heap.size + r.pages * ReadRuntime.page}
      | _ => s
  | .publish =>
      match event with
      | .allocation _ n => {s with state.heap.bump := s.state.heap.bump + n}
      | _ => s
  | .finish => s

def applyTrace (s : State) (e : Event) (pcs : List PC) :=
  (pcs.flatMap (changes (shape e))).foldl (update e) ⟨s,false⟩

theorem complete (s : State) (e : Event) (other : Bool) :
    applyTrace s e (schedule other (shape e)) = ⟨e.next s,e == .exhausted⟩ := by
  unfold applyTrace
  rw [(projection other (shape e)).2.1]
  cases e with
  | allocation r n =>
    cases r with
    | reserved k | refused k =>
      cases k with
      | zero => simp [shape,outcome,mutations,update,Event.next,Route.commit,Route.pages,Route.success]
      | succ k => rfl
    | _ => simp [shape,outcome,mutations,update,Event.next,Route.commit,Route.pages,Route.success]
  | _ => rfl

theorem between {cut other s e} (pre : cut <+: schedule other (shape e)) :
    let t := (applyTrace s e cut).state
    (e.next s).fuel ≤ t.fuel ∧ t.fuel ≤ s.fuel ∧
    s.heap.size ≤ t.heap.size ∧ t.heap.size ≤ (e.next s).heap.size ∧
    s.heap.bump ≤ t.heap.bump ∧ t.heap.bump ≤ (e.next s).heap.bump := by
  obtain ⟨tail,h⟩ := pre
  have mono (store : Store) (cs : List Change) :
      let t := (cs.foldl (update e) store).state
      t.fuel ≤ store.state.fuel ∧ store.state.heap.size ≤ t.heap.size ∧ store.state.heap.bump ≤ t.heap.bump := by
    induction cs generalizing store with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    | cons c cs ih =>
      have one : let t := (update e store c).state
                 t.fuel ≤ store.state.fuel ∧ store.state.heap.size ≤ t.heap.size ∧ store.state.heap.bump ≤ t.heap.bump := by
        cases c <;> cases e <;> simp [update,Event.next,Route.commit] <;> split <;> omega
      have rest := ih (update e store c)
      exact ⟨Nat.le_trans rest.1 one.1,Nat.le_trans one.2.1 rest.2.1,Nat.le_trans one.2.2 rest.2.2⟩
  have init := mono ⟨s,false⟩ (cut.flatMap (changes (shape e)))
  have last := mono (applyTrace s e cut) (tail.flatMap (changes (shape e)))
  have full := complete s e other
  rw [← h,applyTrace,List.flatMap_append,List.foldl_append] at full
  unfold applyTrace at last
  rw [full] at last
  exact ⟨last.1,init.1,init.2.1,last.2.1,init.2.2,last.2.2⟩

end RuntimeImports.Listing
