import KvShim.Binding

namespace KvShim
open KeyValue
open KvIdentity (Session Snapshot Ticket Exclusive Separated view site allowed)

variable {b : Package} {i : Session} {vs : List Visit} {log : List Ticket} {y : Snapshot}

theorem safety (ok : inspect b i vs log = some y)
    (ex : Exclusive i.disk) (apart : Separated i.context.dirs i.disk) (h) :
    let j := log.map Ticket.event
    i.guestRun b.parent = some i.result ∧
    execute b.program i h bound = some (expected i h) ∧
    signalsAt h i vs <+: (expected i h).signals ∧
    (∀ t ∈ tags vs, ∀ u ∈ uses t, allowed i.method u = true) ∧
    Exclusive y.disk ∧ Separated i.context.dirs y.disk ∧
    y.memory = guest i.input j ∧ view y.disk = observe (view i.disk) j ∧
    Safe i.context.policy i.request i.service (view i.disk) j ∧
    (i.result.code < 0 → ∀ s, y.disk.files (site s .value) = i.disk.files (site s .value)) ∧
    (vs ≠ path i → y.returned = none ∧ evaluate (evidence i) (tags vs) = none) := by
  obtain ⟨pkg,valid,sub,_⟩ := acceptance.mp ok
  obtain ⟨guestOk,exclusive,separate,store,mem,safe,_,failed,_⟩ :=
    KvIdentity.safety (inherits ok) ex apart
  exact ⟨guestOk,(progress (exact_package.mpr pkg) valid h).1,growing sub h,
    permitted sub,exclusive,separate,mem,store,safe,failed,
    fun ne => ⟨(settled ok).2.mpr ne,prior sub ne⟩⟩

theorem grant_first {pre rest : List Ticket} {t s a}
    (ok : inspect b i vs (pre ++ t :: rest) = some y)
    (evt : t.event = .action s a) :
    ∃ req g, decode i.request = .ok req ∧ KvIdentity.choose i.context req = some g ∧
      KvIdentity.method a = KvIdentity.which req.op ∧
      s = ⟨g.id,KvIdentity.stem (i.context.digest req.key)⟩ ∧
      [.enter,.grant req (some s)] <+: pre.map Ticket.event ∧
      ∀ edits, edits <+: i.context.dirs.changes →
        ∃ route, ReadProvider.follow (i.context.dirs.system.atCut edits)
          i.context.dirs.root g.path = some route ∧ route.key = g.id ∧
          ∀ r ∈ KvIdentity.roles a, i.context.dirs.system.atCut edits (site s r) = none :=
  (KvIdentity.point (inherits ok) evt).2

theorem refusal {req} (deny : gate i.context.policy i.request = .denied req)
    (ok : inspect b i vs log = some y) :
    y.disk = i.disk ∧ y.memory = i.input ∧ (∀ t ∈ log, t.touches = []) ∧
      i.result.code = -403 ∧ (y.returned = none ∨ y.returned = some (-403)) :=
  KvIdentity.denied deny (inherits ok)

/-- Diagnostics are a separate observation from the reply. Approval
    requires the same five decisions even when both filters are off. -/
def compare (b : Package) (p : KvIdentity.Review) (i : Session) (h : WriteShim.Hooks)
    (vs : List Visit) (log : List Ticket) := do
  guard (KvIdentity.permits p)
  let y ← inspect b i vs log
  let code ← y.returned
  return (code,signalsAt h i vs)

theorem pending (b i h vs log) : compare b {} i h vs log = none := rfl

theorem compared {p h ans} : compare b p i h vs log = some ans ↔
    KvIdentity.permits p = true ∧ b = canonical ∧ prepared i = true ∧
    vs = path i ∧ log = i.tickets ∧ ans = (i.result.code,(expected i h).signals) := by
  have full : signalsAt h i (path i) = (expected i h).signals := by
    simp only [signalsAt,trace,path,(executes _).2,reveals (meaning i).2.2]
    rfl
  constructor
  · intro yes
    simp only [compare,Option.bind_eq_bind,Option.bind_eq_some_iff] at yes
    obtain ⟨_,allow,y,ok,code,done,eq⟩ := yes
    have ended : vs = path i := by
      exact Classical.byContradiction fun ne => by
        rw [(settled ok).2.mpr ne] at done
        contradiction
    rw [(settled ok).1.mpr ended] at done
    cases done
    obtain ⟨pkg,valid,_,history,_⟩ := acceptance.mp ok
    cases eq
    rw [ended,current,if_pos rfl] at history
    exact ⟨by simpa [guard] using allow,pkg,valid,ended,history,by rw [ended,full]⟩
  · rintro ⟨allow,rfl,valid,rfl,rfl,rfl⟩
    have ok := (progress (exact_package.mpr rfl) valid h).2.2
    simp [compare,allow,guard,ok,(settled ok).1.mpr rfl,full]

end KvShim
