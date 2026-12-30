import ActorTransfer.AuditLog

namespace ActorTransfer
open ActorCounter (Bytes Mode modulus)

structure Subject where
  mode : Mode
  inner : Bytes
  outer : Option Bytes
  moduleName : String
  entry : String
  mainId : Nat
  startId : Nat
  target : String
  childId : Nat
  handler : Nat
  functions : List String
  sizes : List Nat
  replaySafe : Bool
  grant : Nat
  deriving DecidableEq, Repr

def expected : Subject :=
  ⟨.actor,binary,none,"sigil","Main",2876357,3796193677,"Worker",workerId,tickId,
    ["Main__Start","Worker__init","Worker__Tick"],[8,8],true,192⟩

/-- The caller chooses the commands independently. Neither an audit nor
    a drain count reconstructs the two inner replies or pre-restart state. -/
structure Report where
  origin : Origin
  commands : List Cmd
  final : Service
  events : List Event
  log : Log
  deriving Repr, DecidableEq

def report (o : Origin) (cs : List Cmd) (r : Service × List Event) : Report :=
  ⟨o,cs,r.1,r.2,project r.2⟩
def outcome (cs : List Cmd) := report readyHost cs (run (install readyHost) cs)
def actual (cs : List Cmd) : Option Report := do
  let o ← launch.map extract
  let result ← execute (install o) cs
  return report o cs result

def accepts (s : Subject) := decide (s = expected)
def legal (cs : List Cmd) := cs.length + 10 < modulus ∧ cs.all admitted = true
instance (cs) : Decidable (legal cs) := by unfold legal;infer_instance
def check (s : Subject) (cs : List Cmd) (r : Report) :=
  accepts s && decide (legal cs) && decide (outcome cs = r)

theorem matches_contract (cs) : actual cs = some (outcome cs) := by
  simp [actual,start_exact,correspondence born,outcome]

theorem sound_check {s cs r} : check s cs r = true ↔
    s = expected ∧ legal cs ∧ actual cs = some r := by
  simp [check,accepts,matches_contract,and_assoc]

theorem checked {s cs r} (ok : check s cs r = true) :
    s = expected ∧ legal cs ∧ r = outcome cs := by
  obtain ⟨eq,valid,hit⟩ := sound_check.mp ok
  rw [matches_contract] at hit
  exact ⟨eq,valid,(Option.some.inj hit).symm⟩

theorem no_second_start (s cs rest r) :
    check s (cs ++ .submit 1 3796193677 [] :: rest) r = false := by
  simp [check,legal,admitted,decodeJob]

theorem unique {s cs r t} (ok : check s cs r = true) (other : check s cs t = true) :
    r = t := (checked ok).2.2.trans (checked other).2.2.symm

theorem no_reordering {s xs ys r} (a : check s xs r = true) (b : check s ys r = true) :
    xs = ys := congrArg Report.commands ((checked a).2.2.symm.trans (checked b).2.2)

theorem all_cuts {s cs r} (ok : check s cs r = true) {xs} (cut : xs <+: cs) :
    ∃ p, check s xs p = true ∧ p.events <+: r.events ∧ p.origin = readyHost ∧
      sound p.final ∧ Conserved 192 p.final.ledger ∧
      [deferred] ++ p.events.flatMap Event.add = p.events.flatMap Event.remove ++ p.final.queue ∧
      p.final.restarts = (p.events.map Event.reset).sum ∧
      Covers p.log (opening ++ p.events.filterMap notice) ∧ p.log.lost + p.log.retained.length < modulus := by
  obtain ⟨rfl,⟨b,a⟩,rfl⟩ := checked ok
  obtain ⟨v,pre,q,n,_⟩ := serial_prefix cut
  have l := cut.length_le
  have le : xs.length + 10 < modulus := by omega
  have yes : xs.all admitted = true := by
    obtain ⟨ys,rfl⟩ := cut
    rw [List.all_append,Bool.and_eq_true] at a
    exact a.1
  have cert : check expected xs (outcome xs) = true :=
    sound_check.mpr ⟨rfl,⟨le,yes⟩,matches_contract xs⟩
  have log := retention (outcome xs).events
  refine ⟨_,cert,pre,rfl,v,(no_amplification xs).1,q,n,log,?_⟩
  change (project (outcome xs).events).lost + (project (outcome xs).events).retained.length < modulus
  rw [log.1,List.length_append]
  have h := List.length_filterMap_le notice (outcome xs).events
  have same : (outcome xs).events.length = xs.length := (history born xs).2.2.2
  have size : opening.length = 10 := rfl
  omega

theorem progress {s cs r} (ok : check s cs r = true)
    {xs ys} (eq : cs = xs ++ ys) {waiting}
    (front : waiting <+: (outcome xs).final.queue) (h : waiting.length ≤ pumps ys) :
    waiting <+: (r.events.drop xs.length).flatMap Event.remove := by
  obtain ⟨_,_,rfl⟩ := checked ok
  subst cs
  have v := history born xs
  simp only [outcome,report,append_run]
  rw [List.drop_left' v.2.2.2]
  exact rank_bound v.1 front h

end ActorTransfer
