import ActorCounter.AuditLog

namespace ActorCounter

/-- Reference execution through the evaluated Wasm blocks. -/
def concrete (s : State) : List Command → Option (State × List Event)
  | [] => some (s,[])
  | a :: cs => do
    let (t,e) ← host s a
    let (u,es) ← concrete t cs
    return (u,e::es)

theorem correspondence {s b} (ok : Valid s b) (cs) :
    concrete s cs = some (run s cs) := by
  induction cs generalizing s with
  | nil => rfl
  | cons a cs ih =>
    have next := preserve (a:=a) (t:=(transition s a).1) (e:=(transition s a).2) ok rfl
    simp [concrete,simulation ok,ih next.1,run]

/-- Confidential coordinator record. Contains popped messages and
    replies which the production audit and drain API do not reveal. -/
structure Report where
  inputs : List Command
  after : State
  events : List Event
  log : Log
  deriving Repr, DecidableEq

def report (cs : List Command) (p : State × List Event) : Report := ⟨cs,p.1,p.2,project p.2⟩

def outcome (s : Subject) (cs : List Command) :=
  report cs (run (initial s.budget) cs)

/-- Rust actor and handler widths and the signed allocation limit on the
    reviewed 64-bit host. Allocation success remains an assumption. -/
def wire : Command → Bool
  | .pump => true
  | .enqueue m => decide (m.receiver < modulus ∧ m.sender.getD 0 < modulus ∧
      m.handler < 4294967296 ∧ m.payload.length < 9223372036854775808 ∧
      m.label.utf8ByteSize < 9223372036854775808)

/-- Commands and the reviewed subject are selected independently of the
    report. Refuse sequences for which the host audit serial could wrap. -/
def check (s : Subject) (cs : List Command) (r : Report) :=
  accepts s && decide (cs.length + 2 < modulus) && cs.all wire && decide (outcome s cs = r)

theorem valid_check {s cs r} : check s cs r = true ↔
    s = reviewed ∧ cs.length + 2 < modulus ∧ cs.all wire = true ∧
    (concrete (initial s.budget) cs).map (report cs) = some r := by
  simp [check,fixed,correspondence (installed _),outcome,and_assoc]

theorem checked {s cs r} (h : check s cs r = true) :
    s = reviewed ∧ r = outcome s cs ∧ Covers r.log ([.load,.spawned] ++ r.events.filterMap notice) := by
  obtain ⟨eq,_,_,yes⟩ := valid_check.mp h
  rw [correspondence (installed _),Option.map_some] at yes
  cases Option.some.inj yes
  exact ⟨eq,rfl,retention _⟩

theorem unique {s cs r t} (a : check s cs r = true) (b : check s cs t = true) : r = t :=
  (checked a).2.1.trans (checked b).2.1.symm

theorem same_input {s xs ys r} (a : check s xs r = true) (b : check s ys r = true) :
    xs = ys := by
  exact congrArg Report.inputs ((checked a).2.1.symm.trans (checked b).2.1)

theorem length_eq (s cs) : (run s cs).2.length = cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons a cs ih => simp [run,ih]

theorem all_cuts {s cs r} (ok : check s cs r = true) {xs} (cut : xs <+: cs) :
    ∃ p, check s xs p = true ∧ p.events <+: r.events ∧ p.events.length = xs.length ∧
      Valid p.after 136 ∧ p.after.count = ticks 136 p.events % modulus ∧
      p.events.flatMap Event.added = p.events.flatMap Event.removed ++ p.after.queue ∧
      (∀ m ∈ p.events.flatMap Event.removed, m.receiver = 1) ∧
      p.log.lost + p.log.retained.length < modulus := by
  obtain ⟨identity,eq,_⟩ := checked ok
  subst s r
  obtain ⟨valid,count,order,authorized,short⟩ := every_prefix cut reviewed.budget
  have safe := (valid_check.mp ok).2.1
  have len := cut.length_le
  have bound : xs.length + 2 < modulus := by omega
  have legal : xs.all wire = true := by
    have all := (valid_check.mp ok).2.2.1
    obtain ⟨ys,rfl⟩ := cut
    rw [List.all_append,Bool.and_eq_true] at all;exact all.1
  have accept : check reviewed xs (outcome reviewed xs) = true := by
    simp only [check, fixed.mpr (rfl : reviewed = reviewed),bound,legal];simp
  have idx := (checked accept).2.2.1
  have low := List.length_filterMap_le notice (outcome reviewed xs).events
  have same : (outcome reviewed xs).events.length = xs.length := length_eq _ _
  refine ⟨_,accept,short,same,valid,count,order,authorized,?_⟩
  rw [idx,List.length_append]
  simp only [List.length_cons,List.length_nil];omega

theorem fair_cut {s cs r} (ok : check s cs r = true)
    {xs ys} (split : cs = xs ++ ys) {waiting}
    (pending : waiting <+: (outcome s xs).after.queue)
    (service : waiting.length ≤ opportunities ys) :
    waiting <+: (r.events.drop xs.length).flatMap Event.removed := by
  obtain ⟨_,eq,_⟩ := checked ok
  subst r cs
  have valid := (history (installed s.budget) xs).1
  have cut := wait_bound valid pending service
  simp only [outcome,report,run_append]
  rw [List.drop_left' (length_eq _ _)]
  exact cut

end ActorCounter
