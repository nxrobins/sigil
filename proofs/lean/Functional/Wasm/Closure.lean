import Functional.Wasm.Joint

/- Inductive closure of the pilot instructions under the selected
   instruction, label and frame contexts. The judgments below never
   call inspect, under, frame or tick. Primitive numeric and local
   operations, direct call lookup and the host use the same equations
   as the evaluator. A stack holds the nearest value first. -/
namespace Functional.Wasm.Spec.Context
open Instantiation

/-- Concatenate at the outer instruction-list level. -/
def append (c : Code) (rest : Code) : Code :=
  match c with
  | .stop => rest
  | .op i k => .op i (append k rest)
  | .block b k => .block b (append k rest)
  | .loop b k => .loop b (append k rest)
  | .cond a b k => .cond a b (append k rest)

theorem append_empty (k : Code) : append k .stop = k := by
  induction k <;> simp_all [append]

theorem append_length (c k : Code) : length (append c k) = length k + length c := by
  induction c <;> simp_all [length,append,Nat.add_assoc]

theorem append_ne {c k : Code} : append c k ≠ k ↔ c ≠ .stop := by
  constructor
  · intro ne eq
    subst c
    exact ne rfl
  · intro ne e
    have h := append_length c k
    rw [e] at h
    cases c <;> simp_all [length]

theorem append_tail (c k : Code) : Tail k (append c k) := by
  induction c with
  | stop => exact .refl
  | op _ _ ih => exact .op ih
  | block _ _ _ ih => exact .block ih
  | loop _ _ _ ih => exact .loop ih
  | cond _ _ _ _ _ ih => exact .cond ih

theorem decompose {out c : Code} (h : Tail out c) : ∃ pre, c = append pre out := by
  induction h with
  | refl => exact ⟨.stop,rfl⟩
  | @op i k _ ih =>
    obtain ⟨pre,rfl⟩ := ih
    exact ⟨.op i pre,rfl⟩
  | @block b k _ ih =>
    obtain ⟨pre,rfl⟩ := ih
    exact ⟨.block b pre,rfl⟩
  | @loop b k _ ih =>
    obtain ⟨pre,rfl⟩ := ih
    exact ⟨.loop b pre,rfl⟩
  | @cond t e k _ ih =>
    obtain ⟨pre,rfl⟩ := ih
    exact ⟨.cond t e pre,rfl⟩

/-- Reduction of a sequence within a single live frame. The block,
    loop and conditional signatures in this pilot have no parameters
    or results. Propagation through a label is distinct from reduction
    inside it. The surrounding code remains outside that label. -/
inductive Derives (s : World) :
    Term → Stack → Nat → List Event → Term → Stack → Nat → List Event → Prop where
  | instruction {i k vs ls f tr t ls' f' tr'} :
    atom s i k vs ls f tr = .step t ls' f' tr' →
    Derives s (.plain vs (.op i k)) ls f tr t ls' f' tr'
  | host {a dt vs k ls f tr t ls' f' tr'} :
    response s a vs k ls f tr = .step t ls' f' tr' →
    Derives s (.reference a dt vs k) ls f tr t ls' f' tr'
  | block {b k ls f tr} :
    Derives s (.plain [] (.block b k)) ls f tr
      (.label ⟨0,none,k⟩ (pack [] b)) ls f tr
  | loop {b k ls f tr} :
    Derives s (.plain [] (.loop b k)) ls f tr
      (.label ⟨0,some b,k⟩ (pack [] b)) ls f tr
  | cond {v yes no k ls f tr} :
    Derives s (.plain [.i32 v] (.cond yes no k)) ls f tr
      (.plain [] (.block (if v = 0 then no else yes) k)) ls f tr
  | descend {l t ls f tr u ls' f' tr'} :
    Derives s t ls f tr u ls' f' tr' →
    Derives s (.label l t) ls f tr (.label l u) ls' f' tr'
  | values {l vs ls f tr} :
    Derives s (.label l (.plain vs .stop)) ls f tr (pack vs l.after) ls f tr
  | branch {l k ls f tr} :
    l.arity = 0 → Derives s (.label l (.plain [] (.op (.br 0) k))) ls f tr
      (pack [] l.resume) ls f tr
  | escape {l k d ls f tr} :
    Derives s (.label l (.plain [] (.op (.br (d+1)) k))) ls f tr
      (.plain [] (.op (.br d) l.after)) ls f tr
  | returning {l v k ls f tr} :
    Derives s (.label l (.plain [.i64 v] (.op .ret k))) ls f tr
      (.plain [.i64 v] (.op .ret l.after)) ls f tr
  | trapLabel {l ls f tr} :
    Derives s (.label l (.trap [] .stop)) ls f tr (.trap [] l.after) ls f tr
  | trapInstrs {before after pre rest ls f tr} :
    (before ≠ [] ∨ pre ≠ .stop) →
    Derives s (.trap (before ++ after) (append pre rest)) ls f tr
      (.trap after rest) ls f tr

inductive FrameRule (s : World) : Machine → Machine → Prop where
  | descend {t u ls f tr ls' f' tr'} :
    Derives s t ls f tr u ls' f' tr' →
    FrameRule s ⟨.frame ls t,f,tr⟩ ⟨.frame ls' u,f',tr'⟩
  | values {ls v f tr} :
    FrameRule s ⟨.frame ls (.plain [.i64 v] .stop),f,tr⟩
      ⟨.done (.returned v),f,.returned v :: tr⟩
  | returning {ls v k f tr} :
    FrameRule s ⟨.frame ls (.plain [.i64 v] (.op .ret k)),f,tr⟩
      ⟨.done (.returned v),f,.returned v :: tr⟩
  | trap {ls f tr} :
    FrameRule s ⟨.frame ls (.trap [] .stop),f,tr⟩ ⟨.done .exhausted,f,tr⟩

theorem rule_step {s t ls f tr u ls' f' tr'}
    (der : Derives s t ls f tr u ls' f' tr') (p : List Scope) :
    Move s (inside p t ls f tr) (inside p u ls' f' tr') := by
  induction der generalizing p with
  | descend d ih => exact ih (_ :: p)
  | @trapInstrs before after pre rest ls f tr ne =>
    apply Or.inr
    exact .cut (gone := before) (kept := after) (append_tail pre rest)
      (ne.imp_right append_ne.mpr)
  | instruction h | host h =>
    refine .inl ⟨⟨_,_,rfl⟩,(lifted ?_ p).symm⟩
    exact h
  | branch h =>
    refine .inl ⟨⟨_,_,rfl⟩,(lifted ?_ p).symm⟩
    simp only [inspect,plain,atom,under,h,if_true]
  | escape =>
    refine .inl ⟨⟨_,_,rfl⟩,(lifted ?_ p).symm⟩
    simp only [inspect,plain,atom,under,depth,pack]
  | block | loop | cond | values | returning | trapLabel =>
    refine .inl ⟨⟨_,_,rfl⟩,(lifted ?_ p).symm⟩
    rfl

theorem frame_step {s m q} (p : FrameRule s m q) : Move s m q := by
  cases p with
  | descend d => exact rule_step d []
  | _ => exact .inl ⟨⟨_,_,rfl⟩,rfl⟩

theorem lift_rule {s t ls f tr u ls' f' tr'}
    (p : List Scope) (d : Derives s t ls f tr u ls' f' tr') :
    Derives s (nest p t) ls f tr (nest p u) ls' f' tr' := by
  induction p generalizing t u with
  | nil => exact d
  | cons l p ih => exact ih (.descend d)

theorem cut_rule (s : World) {m q} (c : Cleanup m q) : FrameRule s m q := by
  cases c with
  | @cut p gone kept ls k out f tr tail ne =>
    obtain ⟨pre,rfl⟩ := decompose tail
    exact .descend (lift_rule p (.trapInstrs (before := gone) (after := kept)
      (ne.imp_right append_ne.mp)))


/-- Local instructions either reduce in place, signal a branch or
    return for their enclosing context, or lie outside the pilot. -/
def Classify (i : Inst) (vs : Stack) : Action → Prop
  | .step .. | .unsupported => True
  | .branch d => i = .br d ∧ vs = []
  | .returning v => i = .ret ∧ vs = [.i64 v]
  | _ => False

theorem atom_class (s : World) (i : Inst) (k : Code) (vs ls : Stack) (f : Nat)
    (tr : List Event) : Classify i vs (atom s i k vs ls f tr) := by
  unfold atom
  dsimp only
  split <;> try unfold direct
  all_goals repeat' first | (solve | simp [Classify]) | split

def Explains (s : World) (t : Term) (ls : Stack) (f : Nat) (tr : List Event) : Action → Prop
  | .step u ls' f' tr' => Derives s t ls f tr u ls' f' tr'
  | .values vs => t = .plain vs .stop
  | .branch d => ∃ k, t = .plain [] (.op (.br d) k)
  | .returning v => ∃ k, t = .plain [.i64 v] (.op .ret k)
  | .abort => t = .trap [] .stop
  | .unsupported => True


theorem plain_rule (s : World) (vs ls : Stack) (f : Nat) (tr : List Event) (c : Code) :
    Explains s (.plain vs c) ls f tr (plain s vs ls f tr c) := by
  cases c with
  | stop => rfl
  | op i k =>
    have h := atom_class s i k vs ls f tr
    rw [plain]
    cases e : atom s i k vs ls f tr with
    | step => exact Derives.instruction e
    | unsupported => trivial
    | branch d =>
      rw [e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨k,rfl⟩
    | returning v =>
      rw [e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨k,rfl⟩
    | _ => rw [e] at h; contradiction
  | block b k => cases vs with
    | nil => exact Derives.block
    | cons => trivial
  | loop b k => cases vs with
    | nil => exact Derives.loop
    | cons => trivial
  | cond t e k =>
    cases vs with
    | nil => trivial
    | cons v rest =>
      cases v <;> cases rest <;> first | exact Derives.cond | trivial

theorem host_rule (s : World) (a : Nat) (dt : Linking.Definition) (vs ls : Stack)
    (k : Code) (f : Nat) (tr : List Event) :
    Explains s (.reference a dt vs k) ls f tr (response s a vs k ls f tr) := by
  have h : (∃ u ls' f' tr', response s a vs k ls f tr = .step u ls' f' tr') ∨
      response s a vs k ls f tr = .unsupported := by
    unfold response
    repeat' first | (solve | exact .inl ⟨_,_,_,_,rfl⟩) | (solve | exact .inr rfl) | split
  rcases h with ⟨u,ls',f',tr',e⟩ | e
  · rw [e]
    exact Derives.host e
  · rw [e]
    trivial

theorem label_rule {s t ls f tr a} (h : Explains s t ls f tr a) (l : Scope) :
    Explains s (.label l t) ls f tr (under l ls f tr a) := by
  cases a with
  | step => exact Derives.descend h
  | values =>
    cases h
    exact Derives.values
  | branch d =>
    obtain ⟨k,rfl⟩ := h
    cases d with
    | zero =>
      rw [under]
      split
      · exact Derives.branch (by assumption)
      · trivial
    | succ d =>
      rw [under,depth]
      exact Derives.escape
  | returning v =>
    obtain ⟨k,rfl⟩ := h
    exact Derives.returning
  | abort =>
    cases h
    exact Derives.trapLabel
  | unsupported => trivial

theorem inspect_rule (s : World) (t : Term) (ls : Stack) (f : Nat) (tr : List Event) :
    Explains s t ls f tr (inspect s ls f tr t) := by
  induction t with
  | plain => exact plain_rule _ _ _ _ _ _
  | reference => exact host_rule _ _ _ _ _ _ _ _
  | label l _ ih => exact label_rule ih l
  | trap vs k =>
    rw [inspect]
    split
    · have h := Derives.trapInstrs (s := s) (before := vs) (after := []) (pre := k)
        (rest := .stop) (ls := ls) (f := f) (tr := tr) ((discard_iff vs k).mp (by assumption))
      rw [List.append_nil,append_empty] at h
      exact h
    · rename_i nd
      have eq : vs = [] ∧ k = .stop := by
        rw [discard_iff] at nd
        simpa using nd
      rw [eq.1,eq.2]
      rfl


theorem valid_frame {s t ls f tr a} (h : Explains s t ls f tr a)
    (ok : (frame f tr a).phase ≠ .invalid) :
    FrameRule s ⟨.frame ls t,f,tr⟩ (frame f tr a) := by
  cases a with
  | step => exact .descend h
  | values vs =>
    cases h
    cases vs with
    | nil => exact False.elim (ok rfl)
    | cons v rest =>
      cases v <;> cases rest <;> first | exact .values | exact False.elim (ok rfl)
  | returning v =>
    obtain ⟨k,rfl⟩ := h
    exact .returning
  | abort =>
    cases h
    exact .trap
  | _ => exact False.elim (ok rfl)

theorem move_rule {s m q} (step : Move s m q) (ok : q.phase ≠ .invalid) :
    FrameRule s m q := by
  rcases step with ⟨⟨ls,t,live⟩,rfl⟩ | cut
  · rcases m with ⟨ph,f,tr⟩
    change ph = _ at live
    subst ph
    exact valid_frame (inspect_rule _ _ _ _ _) ok
  · exact cut_rule s cut

/-- The evaluator includes a diagnostic invalid state. Prove this
    alternative impossible for every outgoing edge of a reached state,
    even when the chosen path has already made partial discards. -/
theorem outgoing {s xs b path n} (sound : AllChoices s xs b)
    (p : Prefix (staged (body s) xs) (startAt (body s) xs b) path n) (q : Machine) :
    FrameRule (staged (body s) xs) (path n) q ↔ Move (staged (body s) xs) (path n) q := by
  refine ⟨frame_step,fun step => move_rule step ?_⟩
  let longer := fun i => if i ≤ n then path i else q
  have ext : Prefix (staged (body s) xs) (startAt (body s) xs b) longer (n+1) := by
    refine ⟨by simp [longer,p.1],?_⟩
    intro i hi
    by_cases e : i = n
    · subst i
      simpa [longer,Nat.not_succ_le_self] using step
    · simpa only [longer,if_pos (show i ≤ n by omega),if_pos (show i+1 ≤ n by omega)] using
        p.2 i (by omega)
  obtain ⟨_,_,safe,_⟩ := sound.traces _ _ ext
  simpa [longer,Nat.not_succ_le_self] using (safe _ (Nat.le_refl _)).2.1

def Trace (world : World) (m : Machine) (path : Nat → Machine) (n : Nat) :=
  path 0 = m ∧ ∀ i < n, FrameRule world (path i) (path (i+1))

theorem to_prefix {world m path n} (p : Trace world m path n) :
    Prefix world m path n := ⟨p.1,fun i hi => frame_step (p.2 i hi)⟩

theorem paths_iff {s xs b} (sound : AllChoices s xs b) (path : Nat → Machine) (n : Nat) :
    Trace (staged (body s) xs) (startAt (body s) xs b) path n ↔
    Prefix (staged (body s) xs) (startAt (body s) xs b) path n := by
  refine ⟨to_prefix,fun p => ⟨p.1,?_⟩⟩
  intro i hi
  have prev : Prefix (staged (body s) xs) (startAt (body s) xs b) path i :=
    ⟨p.1,fun j hj => p.2 j (by omega)⟩
  exact (outgoing sound prev _).mpr (p.2 i hi)

theorem path_prefix {s m n q} (p : Path s m n q) : Prefix s m (run s m) n := by
  induction p with
  | start => exact ⟨rfl,by intros; omega⟩
  | @more n x y prev step ih =>
    refine ⟨ih.1,?_⟩
    intro i hi
    by_cases e : i = n
    · subst i
      rw [← path_eq (.more prev step),← path_eq prev]
      exact .inl step
    · exact ih.2 i (by omega)


def RunsByRules (s : Subject) (xs : Array UInt8) (b : Nat) :=
  Trace (staged (body s) xs) (startAt (body s) xs b)

def Halted (world : World) (m : Machine) := ¬ ∃ q, FrameRule world m q

theorem terminal_halted (w : World) (c : Config) : Halted w (finalState c) := by
  rintro ⟨q,step⟩
  obtain ⟨_,_,live⟩ : ∃ ls t, (finalState c).phase = .frame ls t := by
    generalize finalState c = m at *
    cases step <;> exact ⟨_,_,rfl⟩
  cases c with
  | mk pc f tr => cases pc <;> contradiction

/-- All finite derivations have ordered AIR witnesses. Maximal ones
    agree on the exact outcome. A witness for the terminal case also
    rules out acceptance through an empty set of derivations. -/
structure RuleAgreement (s : Subject) (xs : Array UInt8) (b : Nat) : Prop where
  same : ∀ path n, RunsByRules s xs b path n ↔
    Prefix (staged (body s) xs) (startAt (body s) xs b) path n
  choices : ∀ path n, RunsByRules s xs b path n → ∀ q,
    FrameRule (staged (body s) xs) (path n) q ↔ Move (staged (body s) xs) (path n) q
  exists_run : ∃ n ≤ 2753184, RunsByRules s xs b (history s xs b) n ∧
    Halted (staged (body s) xs) (history s xs b n) ∧
    history s xs b n = finalState (expected s xs b)
  executions : ∀ path n, RunsByRules s xs b path n →
    (∀ i ≤ n, (path i).phase ≠ .invalid) ∧
    (∀ i < n, Replies (path i) (path (i+1))) ∧
    ∃ t, within t (Schedule.limits xs) ∧ Joint (together s xs b path) t n ∧
      (Halted (staged (body s) xs) (path n) →
        t = Schedule.limits xs ∧ path n = finalState (expected s xs b))
  finite : ¬ ∃ path : Nat → Machine, path 0 = startAt (body s) xs b ∧
    ∀ i, FrameRule (staged (body s) xs) (path i) (path (i+1))

theorem rule_agreement (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    RuleAgreement s xs b := by
  have sound := all_choices s xs hx b
  refine ⟨paths_iff sound,fun _ _ p => outgoing sound (to_prefix p),?_,?_,?_⟩
  · obtain ⟨n,le,p⟩ := sound.canonical.complete
    have eq : history s xs b n = finalState (expected s xs b) := (path_eq p).symm
    exact ⟨n,le,(paths_iff sound _ _).mpr (path_prefix p),by rw [eq]; exact terminal_halted _ _,eq⟩
  · intro path n derivation
    have p := to_prefix derivation
    obtain ⟨_,_,valid,_,answers,result⟩ := sound.traces path n p
    obtain ⟨t,le,full,joint⟩ := (schedules s xs hx b).all path n p
    refine ⟨fun i hi => (valid i hi).2.1,answers,t,le,joint,?_⟩
    intro halt
    have stop : ¬ ∃ q, Move (staged (body s) xs) (path n) q := by
      rintro ⟨q,step⟩
      exact halt ⟨q,(outgoing sound p q).mpr step⟩
    exact ⟨full stop,result stop⟩
  · rintro ⟨path,hz,live⟩
    exact sound.finite ⟨path,hz,fun i => frame_step (live i)⟩

end Functional.Wasm.Spec.Context
