import Functional.Wasm.Space

namespace Functional.Wasm.Spec

def embed : Config → Redex
  | ⟨.live c lbl ls vs,f,tr⟩ => ⟨.region c lbl ls vs,f,tr⟩
  | ⟨.halt r,f,tr⟩ => ⟨.finished r,f,tr⟩

def Safe (c : Config) : Prop :=
  c.pc ≠ .halt .trap ∧ ∀ x, c.pc ≠ .halt (.forbidden x)

def Reaches (mem : Memory) (r t : Redex) : Prop :=
  ∃ n ≤ segments r.focus + 4, many mem n r = t

theorem jump_small {d : Nat} {lbl : List Label} {ls : Stack}
    (h : jump d lbl ls ≠ .halt .trap) : d < lbl.length := by
  apply Classical.byContradiction
  intro hle
  have he : lbl.drop d = [] := List.drop_eq_nil_of_le (by omega)
  simp [jump,he] at h

theorem branch (mem : Memory) (d : Nat) (k : Code) (lbl : List Label)
    (ls : Stack) (f : Nat) (tr : List Event) (h : jump d lbl ls ≠ .halt .trap) :
    many mem (d+1) ⟨.region (.op (.br d) k) lbl ls [],f,tr⟩ =
      embed ⟨jump d lbl ls,f,tr⟩ := by
  induction d generalizing lbl k with
  | zero =>
    cases lbl with
    | nil => exact False.elim (h rfl)
    | cons => rfl
  | succ d ih =>
    cases lbl with
    | nil => exact False.elim (h rfl)
    | cons l rest => exact ih l.exit rest h

theorem propagate (mem : Memory) (v : Option Word) (n f : Nat) (tr : List Event) :
    many mem (n+1) ⟨.escape v n,f,tr⟩ = reduce mem ⟨.escape v 0,f,tr⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem host_sim (xs : Array UInt8) (x : Nat) (k : Code) (lbl : List Label)
    (ls vs : Stack) (f : Nat) (tr : List Event)
    (h : Safe (instructionStep xs (.call x) k lbl ls vs f tr)) :
    Reaches (placed xs) ⟨.region (.op (.call x) k) lbl ls vs,f,tr⟩
      (embed (instructionStep xs (.call x) k lbl ls vs f tr)) := by
  cases x with
  | succ x => exact False.elim (h.2 (x+1) rfl)
  | zero =>
    cases vs with
    | nil => exact False.elim (h.2 0 rfl)
    | cons v vs =>
      cases v with
      | i64 => exact False.elim (h.2 0 rfl)
      | i32 a =>
        by_cases he : a = 1
        · subst a
          cases f with
          | zero =>
            exact ⟨lbl.length+1+1+2,Nat.le_refl _,propagate (placed xs) none (lbl.length+1) 0 tr⟩
          | succ => exact ⟨2,by omega,rfl⟩
        · simp only [instructionStep, if_pos he] at h
          exact False.elim (h.1 rfl)

set_option maxHeartbeats 1500000 in
theorem operation_sim (xs : Array UInt8) (i : Inst) (k : Code) (lbl : List Label)
    (ls vs : Stack) (f : Nat) (tr : List Event)
    (h : Safe (instructionStep xs i k lbl ls vs f tr)) :
    Reaches (placed xs) ⟨.region (.op i k) lbl ls vs,f,tr⟩
      (embed (instructionStep xs i k lbl ls vs f tr)) := by
  cases i with
  | call x => exact host_sim xs x k lbl ls vs f tr h
  | br d =>
    cases vs with
    | nil =>
      have hd := jump_small (d := d) (lbl := lbl) (ls := ls) h.1
      exact ⟨d+1,by simp only [segments]; omega,branch _ d k lbl ls f tr h.1⟩
    | cons => exact False.elim (h.1 rfl)
  | brIf d =>
    cases vs with
    | nil => exact False.elim (h.1 rfl)
    | cons v tail =>
      cases v <;> cases tail <;> try exact False.elim (h.1 rfl)
      rename_i a
      by_cases he : a = 0
      · subst a; exact ⟨1,by omega,rfl⟩
      · simp only [instructionStep, if_neg he] at h ⊢
        have hd := jump_small (d := d) (lbl := lbl) (ls := ls) h.1
        refine ⟨d+1+1,by simp only [segments]; omega,?_⟩
        rw [many]
        simp only [reduce,operation,if_neg he]
        exact branch _ d k lbl ls f tr h.1
  | ret =>
    cases vs with
    | nil => exact False.elim (h.1 rfl)
    | cons v tail =>
      cases v <;> cases tail <;> try exact False.elim (h.1 rfl)
      rename_i a
      exact ⟨lbl.length+1+1+1,by simp [segments],propagate _ (some a) (lbl.length+1) f tr⟩
  | const32 | const64 => exact ⟨1,by omega,rfl⟩
  | get x =>
    cases he : ls[x]? with
    | none =>
      simp only [instructionStep,he] at h
      exact False.elim (h.1 rfl)
    | some => exact ⟨1,by omega,by simp only [many,reduce,operation,he,instructionStep,embed]⟩
  | set x =>
    cases vs with
    | nil => exact False.elim (h.1 rfl)
    | cons =>
      by_cases hh : x < ls.length
      · exact ⟨1,by omega, by simp only [many,reduce,operation,if_pos hh,instructionStep,embed]⟩
      · simp only [instructionStep,if_neg hh] at h
        exact False.elim (h.1 rfl)
  | load8 =>
    cases vs with
    | nil => exact False.elim (h.1 rfl)
    | cons v tail =>
      cases v with
      | i64 => exact False.elim (h.1 rfl)
      | i32 a =>
        cases he : page xs a.toNat with
        | none =>
          simp only [instructionStep,he] at h
          exact False.elim (h.1 rfl)
        | some =>
          exact ⟨1,by omega,by simp only [many,reduce,operation,load_page,he,Option.map_some,instructionStep,embed]⟩
  | eqz | wrap | extend =>
    cases vs with
    | nil => exact False.elim (h.1 rfl)
    | cons v tail =>
      cases v <;> try exact False.elim (h.1 rfl)
      refine ⟨1,by omega,?_⟩
      simp only [many,reduce,operation,instructionStep,embed]
      first | rw [compare_zero] | rw [wrap_word] | rw [extend_word]
  | add | mul | ltS | eq =>
    cases vs with
    | nil => exact False.elim (h.1 rfl)
    | cons v tail =>
      cases v <;> cases tail <;> try exact False.elim (h.1 rfl)
      rename_i _ w _
      cases w <;> try exact False.elim (h.1 rfl)
      refine ⟨1,by omega,?_⟩
      simp only [many,reduce,operation,instructionStep,embed]
      first | rw [add_words] | rw [mul_words] | rw [compare_signed] | rw [compare_words]

theorem step_sim (xs : Array UInt8) (c : Config) (h : Safe (step xs c)) :
    Reaches (placed xs) (embed c) (embed (step xs c)) := by
  rcases c with ⟨pc,f,tr⟩
  cases pc with
  | halt => exact ⟨0,Nat.zero_le _,rfl⟩
  | live code lbl ls vs =>
    cases code with
    | op => exact operation_sim _ _ _ _ _ _ _ _ h
    | stop =>
      cases lbl <;> cases vs <;> first | exact ⟨1,by omega,rfl⟩ | exact False.elim (h.1 rfl)
    | block | loop =>
      cases vs <;> first | exact ⟨1,by omega,rfl⟩ | exact False.elim (h.1 rfl)
    | cond =>
      cases vs with
      | nil => exact False.elim (h.1 rfl)
      | cons v tail =>
        cases v <;> cases tail <;> first | exact ⟨2,by omega,rfl⟩ | exact False.elim (h.1 rfl)

def execute (s : Subject) (xs : Array UInt8) (f n : Nat) : Redex :=
  many (placed xs) n (embed (start (body s) xs f))

theorem space_bound (s : Subject) (xs : Array UInt8) (b n : Nat) :
    space (execute s xs b n).focus := by
  induction n with
  | zero =>
    obtain ⟨hl,hc⟩ := starts_small s
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _,trivial,hc⟩
    simp
    omega
  | succ n ih =>
    unfold execute at ih ⊢
    rw [many_add]
    exact reduce_space _ _ ih

theorem walk_sim (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat) :
    ∃ m ≤ 7*n, execute s xs b m = embed (wasm s xs b n) := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ n ih =>
    have hs : Safe (wasm s xs b (n+1)) := by
      constructor
      · intro h
        have := no_fault s xs hx b (n+1) h
        simp at this
      · intro x h
        have := no_fault s xs hx b (n+1) h
        simp at this
    have he : wasm s xs b (n+1) = step xs (wasm s xs b n) := by
      unfold wasm
      rw [compose]
      rfl
    rw [he] at hs ⊢
    obtain ⟨m,hb,hm⟩ := ih
    obtain ⟨d,hc,hd⟩ := step_sim xs _ hs
    have bound := segments_bound (space_bound s xs b m)
    rw [hm] at bound
    refine ⟨m+d,by omega,?_⟩
    unfold execute at hm ⊢
    rw [many_add,hm,hd]

theorem finishes (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    ∀ m ≥ 7*nWasm xs, execute s xs b m = embed (expected s xs b) := by
  obtain ⟨n,hb,hn⟩ := walk_sim s xs hx b (nWasm xs)
  rw [wasm_result s xs hx b _ (Nat.le_refl _)] at hn
  intro m hlimit
  have hm := Nat.le_trans hb hlimit
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold execute at hn ⊢
  rw [many_add,hn]
  have hh := expected_halts s xs b
  cases he : expected s xs b with
  | mk pc f tr =>
    rw [he] at hh
    cases pc with
    | live => simp at hh
    | halt =>
      clear hm hn hlimit
      induction k with
      | zero => rfl
      | succ k ih => exact ih


def sample (r : Redex) : Snapshot := (r.events,r.credit)

theorem sample_embed (c : Config) : sample (embed c) = snap c := by
  rcases c with ⟨pc,f,tr⟩
  cases pc <;> rfl

set_option maxHeartbeats 1000000 in
theorem advances_operation (mem : Memory) (i : Inst) (k : Code) (labels : List Label)
    (ls vs : Stack) (f : Nat) (tr : List Event) :
    Advances (tr,f) (sample (operation mem i k labels ls vs f tr)) := by
  cases i <;> simp only [operation]
  all_goals repeat' split
  all_goals simp [Advances, sample, total, debits]

theorem advances_reduce (mem : Memory) (r : Redex) :
    Advances (sample r) (sample (reduce mem r)) := by
  rcases r with ⟨pc,f,tr⟩
  cases pc with
  | region code lbl ls vs =>
    cases code with
    | op i k => exact advances_operation mem i k lbl ls vs f tr
    | _ =>
      simp only [reduce]
      all_goals repeat' split
      all_goals first | exact ⟨rfl, .inl rfl⟩ | exact advances_operation _ _ _ _ _ _ _ _
  | invokeHost =>
    simp only [reduce]
    repeat' split
    all_goals simp [Advances, sample, total, debits, Nat.add_comm, Nat.add_left_comm]
  | escape v n =>
    cases n <;> cases v <;> simp [reduce,Advances,sample,total,debits]
  | _ => exact ⟨rfl, .inl rfl⟩

theorem chain_reductions (s : Subject) (xs : Array UInt8) (b : Nat) :
    Chain (fun n => sample (execute s xs b n)) b := by
  refine ⟨rfl,fun n => ?_⟩
  simp only [execute]
  rw [many_add]
  exact advances_reduce _ _

theorem both_ways (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat)
    (v : Snapshot) :
    (∃ n, snap (wasm s xs b n) = v) ↔ (∃ n, sample (execute s xs b n) = v) := by
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨m,_,hm⟩ := walk_sim s xs hx b n
    exact ⟨m,by rw [hm,sample_embed]⟩
  · rintro ⟨n,rfl⟩
    let m := 7*nWasm xs
    have hm := finishes s xs hx b
    have eq : sample (execute s xs b (m+n)) = snap (wasm s xs b (nWasm xs)) := by
      rw [hm _ (by omega),sample_embed,wasm_result s xs hx b _ (Nat.le_refl _)]
    obtain ⟨j,_,hj⟩ :=
      matching_prefix (chain_reductions s xs b) (chain_wasm s xs b) eq n (by omega)
    exact ⟨j,hj.symm⟩


theorem fixed_result (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b n : Nat) (h : reduce (placed xs) (execute s xs b n) = execute s xs b n) :
    execute s xs b n = embed (expected s xs b) := by
  let k := 7*nWasm xs
  have hk := finishes s xs hx b
  have eq := hk (n+k) (by omega)
  unfold execute at eq ⊢
  rw [many_add] at eq
  suffices hs : ∀ m, many (placed xs) m (execute s xs b n) = execute s xs b n by
    exact (hs k).symm.trans eq
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [many,h,ih]

theorem supported (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat) :
    (execute s xs b n).focus ≠ .unsupported := by
  intro he
  have h := fixed_result s xs hx b n (by
    cases hr : execute s xs b n with
    | mk foc f tr =>
      rw [hr] at he
      change foc = _ at he
      subst foc
      rfl)
  rw [h] at he
  cases hc : expected s xs b with
  | mk pc f tr =>
    cases pc <;> simp [hc,embed] at he

theorem host_only (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat)
    {addr k lbl ls vs}
    (h : (execute s xs b n).focus = .invokeHost addr k lbl ls vs) :
    addr = 0 ∧ ∃ t, vs = .i32 1 :: t := by
  have good := supported s xs hx b (n+1)
  have he : execute s xs b (n+1) = reduce (placed xs) (execute s xs b n) := by
    unfold execute
    rw [many_add]
    rfl
  rw [he] at good
  cases hr : execute s xs b n with
  | mk foc f tr =>
    rw [hr] at h good
    change foc = _ at h
    subst foc
    cases addr with
    | succ => exact False.elim (good rfl)
    | zero =>
      cases vs with
      | nil => exact False.elim (good rfl)
      | cons v tail =>
        cases v with
        | i64 => exact False.elim (good rfl)
        | i32 a =>
          by_cases ha : a = 1
          · exact ⟨rfl,tail,by rw [ha]⟩
          · simp only [reduce, if_neg ha] at good
            exact False.elim (good rfl)

end Functional.Wasm.Spec
