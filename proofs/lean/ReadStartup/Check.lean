import ReadStartup.Entry
import ReadRuntime.Inverse

namespace ReadStartup
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open CsvRead ReadRuntime

structure Subject where
  previous : ReadHelpers.Subject
  gates : List Branch
  call : List Nat
  lookup : List Nat
  parameters : List (List Nat)
  shim : ReadHelpers.Program Callback.Op

def canonical : Subject :=
  ⟨ReadHelpers.canonical,program,entryBlocks,canonicalPath,
    [parameterPath 0,parameterPath 1],Callback.graph⟩

def accepts (s : Subject) :=
  ReadHelpers.accepts s.previous &&
    decide (s.gates = program ∧ s.call = entryBlocks ∧ s.lookup = canonicalPath ∧
      s.parameters = [parameterPath 0,parameterPath 1] ∧ s.shim = Callback.graph)

theorem exact {s} : accepts s = true ↔ s = canonical := by
  cases s
  simp [accepts,ReadHelpers.exact_subject,canonical]

inductive Result where
  | stopped (gate : Gate) (actions : Journal)
  | guest (report : Report)

/-- Category refusal is a certificate decision. A normal startup failure
    records any partial allocation. Missing evidence and invalid budgets
    cannot produce a modeled success. -/
def launch (s : Subject) (c : Config) (r : Request) (host : Host) (b : Nat) :
    Option Result := do
  guard (accepts s)
  if !r.category then return .guest .refused
  guard (b < 18446744073709551616)
  match (walk (test c r.roots.length r.input.length) s.gates).failed with
  | some g => return .stopped g (attempts c r)
  | none =>
    let h := connected host c.writes r
    let x := prepared c.writes r
    let o ← dispatch h r x.memory
    let report ← resumeGuest r h x.memory b o
    return .guest report

variable {s : Subject} {r : Request} {c : Config} {h : Host} {b : Nat}

theorem mismatch (no : s ≠ canonical) (c r h b) : launch s c r h b = none := by
  simp [launch,guard,Bool.eq_false_iff.mpr (mt exact.mp no)]

theorem refused (pass : accepts s = true) (bad : r.category = false) (c h b) :
    launch s c r h b = some (.guest .refused) := by
  simp [launch,guard,pass,bad]

theorem invalid (pass : accepts s = true) (cat : r.category = true)
    (bad : 18446744073709551616 ≤ b) (c h) : launch s c r h b = none := by
  simp [launch,guard,pass,cat,Nat.not_lt.mpr bad]

theorem stopped (pass : accepts s = true) (cat : r.category = true)
    (budget : b < 18446744073709551616) {g} (bad : (startup c r).failed = some g) (h) :
    launch s c r h b = some (.stopped g (attempts c r)) ∧ 78 ∉ (startup c r).blocks := by
  refine ⟨?_,(no_call bad).1⟩
  obtain rfl := exact.mp pass
  change (walk _ program).failed = some g at bad
  simp [launch,guard,pass,cat,budget,show canonical.gates = program by rfl,bad]

theorem link (pass : accepts s = true) (cat : r.category = true)
    (budget : b < 18446744073709551616) (good : Ready c r) (h) :
    launch s c r h b =
      (verify s.previous.reader r (connected h c.writes r) (prepared c.writes r).memory b).map
        Result.guest := by
  have ok : Fits c.writes r.input.length := good.2.2.2.2.2.2.2.2.1
  have pos := (placed (r:=r) h ok).2
  obtain rfl := exact.mp pass
  have yes : ReadRuntime.check canonical.previous.reader = true := ReadRuntime.exact.mpr rfl
  have steps := (iff_ready c r).mpr good
  change (walk _ program).failed = none at steps
  rw [consistent yes pos budget]
  simp [launch,guard,pass,cat,budget,show canonical.gates = program by rfl,steps,
    sent pos,run,executes pos]
  cases resumeGuest r (connected h c.writes r) (prepared c.writes r).memory b
    (path (connected h c.writes r) r) <;> rfl

theorem agreement (pass : accepts s = true) (cat : r.category = true)
    (budget : b < 18446744073709551616) (good : Ready c r)
    (stable : Stable ((connected h c.writes r).world r) r) :
    launch s c r h b =
      (invoke .csv r ((connected h c.writes r).world r) (prepared c.writes r).memory b).map
        Result.guest := by
  have yes : ReadRuntime.check s.previous.reader = true := by
    rw [exact.mp pass]; exact ReadRuntime.exact.mpr rfl
  have pos := (placed h (r:=r) (w:=c.writes) good.2.2.2.2.2.2.2.2.1).2
  rw [link pass cat budget good,consistent yes pos budget,refines pos stable]

end ReadStartup
