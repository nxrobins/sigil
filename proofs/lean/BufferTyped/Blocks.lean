import BufferTyped.Actions
import BufferCore.Prefixes

namespace BufferTyped
open BufferCore

structure Point where
  cursor : Cursor
  bindings : Bindings
deriving DecidableEq, Repr

abbrev Layout := List Point

def target (l : Layout) (σ : Symbols) (k : Nat) (c : Cursor) : Bool :=
  match l[k]? with
  | none => false
  | some p => decide (p.cursor = c) && carries σ p.bindings

def transfer (l : Layout) (σ : Symbols) : Flow → Exit → Bool
  | .jump c,.jump i => target l σ i c
  | .ret e,.ret i => decide (σ i = some e)
  | .branch e y n,.branch i j k _ | .loop e y n,.loop i j k =>
    decide (σ i = some e) && target l σ j y && target l σ k n
  | _,_ => false

def verify (l : Layout) (e : Flow) (exit : Exit) :
    List Action → Bindings → List Op → Bool
  | [],b,ops => (ops.foldlM scalar (symbols b)).any (fun σ => transfer l σ e exit)
  | a::rest,b,ops => match matchAction b a ops with
    | some d => verify l e exit rest d (ops.drop (a.silent+1))
    | none => false

def link (l : Layout) (p : Point) (block : Block) :=
  let (a,e) := pending p.cursor
  verify l e block.exit a p.bindings block.ops

def arguments : Bindings := [(0,0),(1,1)]

def validates (p : Body) (q : Program) (l : Layout) : Bool :=
  decide (l[0]? = some ⟨[.code p],arguments⟩) &&
    (List.range l.length).all fun i =>
      match l[i]?, q.blocks[i]? with
      | some t,some block => link l t block
      | _,_ => false

/-- Boundary relation. At a jump only names live at the successor
    must agree. World equality includes all memory cells and events. -/
inductive Aligned (l : Layout) : Machine → State → Prop where
  | live {p k v r} (w : World) (entry : l[k]? = some p)
      (ok : Represents v r p.bindings) :
      Aligned l ⟨.live p.cursor,v,w⟩ ⟨.live k,r,w⟩
  | fault (v r w) : Aligned l ⟨.fault,v,w⟩ ⟨.invalid,r,w⟩
  | space (v r w) : Aligned l ⟨.noSpace,v,w⟩ ⟨.noSpace,r,w⟩
  | done (u v r w) : Aligned l ⟨.done u,v,w⟩ ⟨.done u,r,w⟩
  | denied (v r w) : Aligned l ⟨.denied,v,w⟩ ⟨.refused,r,w⟩

theorem landed {v r σ l k c} (m : Models v r σ) (h : target l σ k c = true) (w) :
    Aligned l ⟨.live c,v,w⟩ ⟨.live k,r,w⟩ := by
  unfold target at h
  split at h
  · contradiction
  · rename_i p entry
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [←h.1]
    exact .live w entry (kept m h.2)

def terminate (s : State) (e : Exit) :=
  match e with
  | .loop .. => finish (exec s .pay) e
  | _ => finish s e

theorem transfer_sound {v r σ l e z} (m : Models v r σ)
    (h : transfer l σ e z = true) (c k w) :
    Aligned l (dispatch ⟨.live c,v,w⟩ e) (terminate ⟨.live k,r,w⟩ z) := by
  cases e with
  | jump next =>
    cases z <;> simp [transfer] at h
    exact landed m h w
  | ret value =>
    cases z <;> simp [transfer] at h
    simp only [dispatch,terminate,finish,m h]
    exact .done ..
  | branch e y n =>
    cases z <;> simp [transfer] at h
    obtain ⟨⟨eq,yes⟩,no⟩ := h
    simp only [dispatch,terminate,finish,m eq]
    split
    · exact landed m no w
    · exact landed m yes w
  | loop e y n =>
    cases z <;> simp [transfer] at h
    obtain ⟨⟨eq,yes⟩,no⟩ := h
    by_cases low : w.fuel = 0
    · simp only [dispatch,terminate,finish,exec,if_pos low]
      exact .denied ..
    · simp only [dispatch,terminate,exec,if_neg low,finish,m eq]
      split
      · exact landed m no w.pay
      · exact landed m yes w.pay
  | fault => cases z <;> contradiction

theorem verification_sound {l e z a b ops u s}
    (h : verify l e z a b ops = true) (rel : Paired b u s) :
    Aligned l (dispatch (a.foldl perform u) e) (terminate (ops.foldl exec s) z) := by
  induction a generalizing b ops u s with
  | nil =>
    cases sc : ops.foldlM scalar (symbols b) <;> simp [verify,sc] at h
    cases rel with
    | fault =>
      rw [after_failure (.inl rfl)]
      cases z <;> exact .fault ..
    | space =>
      rw [after_failure (.inr rfl)]
      cases z <;> exact .space ..
    | @live v r c k w live =>
      obtain ⟨_,eq,m⟩ := scalars_sound (seeded live) sc w k
      rw [eq]
      exact transfer_sound m h c k w
  | cons first rest ih =>
    cases sc : matchAction b first ops <;> simp only [verify,sc] at h
    · contradiction
    have next := ih h (action_sound rel sc)
    rw [←List.foldl_append,List.take_append_drop] at next
    exact next

theorem linked {p q l t} {i : Nat} (h : validates p q l = true) (get : l[i]? = some t) :
    ∃ block, q.blocks[i]? = some block ∧ link l t block = true := by
  have lt : i < l.length := by
    by_cases bad : l.length ≤ i
    · rw [List.getElem?_eq_none bad] at get
      contradiction
    · omega
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr lt)
  cases read : q.blocks[i]? <;> simp [get,read] at ok
  exact ⟨_,rfl,ok⟩

theorem block_sound {p q l s u} (h : validates p q l = true) (rel : Aligned l u s) :
    Aligned l (tick u) (step q true s) := by
  cases rel with
  | fault => exact .fault ..
  | space => exact .space ..
  | done => exact .done ..
  | denied => exact .denied ..
  | @live t i v r w get ok =>
    obtain ⟨block,read,cert⟩ := linked h get
    simp only [tick,step,read]
    unfold link at cert
    cases e : pending t.cursor with
    | mk a cond =>
      rw [e] at cert
      have sim := verification_sound cert (.live t.cursor i w ok)
      cases block with
      | mk ops exit => cases exit <;> exact sim

theorem sync {p q l u s} (ok : validates p q l = true) (rel : Aligned l u s)
    (k : Nat) : Aligned l (walk k u) (run q true k s) := by
  induction k generalizing u s with
  | zero => exact rel
  | succ k ih => exact ih (block_sound ok rel)

theorem simulation {p q l} (h : validates p q l = true) (xs : Array UInt8)
    (b k : Nat) : Aligned l (execute p xs b k) (run q true k (start xs b)) := by
  have beginAt := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have first : Aligned l (initial p xs b) (start xs b) := by
    apply Aligned.live _ beginAt
    intro z mem
    simp [arguments] at mem
    rcases mem with rfl|rfl <;> rfl
  exact sync h first k

end BufferTyped
