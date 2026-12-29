import StreamCursor.Journal
namespace StreamCursor
open StreamLine StreamBudget StreamController

variable {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes} {cs : List Pulse}
  {o : Observation}

theorem succeeds (r) : visible r = .normal (.stop .ok) ↔ r = .normal (.stop .ok) := by
  unfold visible
  split <;> simp

theorem success (raw : Representable p)
    (run : StreamController.drive i e p b source cs = some o) :
    let z := session i e p b source cs
    z.pc.1 = .normal (.stop .ok) →
      gate p ∧ z.handles.output = through source ∧
      z.handles.output = (view z.events).written ∧
      (10 ∉ z.handles.output → z.handles.rd = source.length) ∧
      b = z.pc.2 + z.handles.wr + Tight.overhead z.events := by
  intro z done
  obtain ⟨pc,_,_,es,_⟩ := history raw run
  have h := (succeeds _).mp ((congrArg Prod.fst pc).symm.trans done)
  obtain ⟨a,out,eof,cost⟩ := exactly run h
  have mem := (agrees raw run).2
  have eq : z.handles.output = o.memory.sink := congrArg Memory.sink mem
  have w := (offsets raw run).2.2.2
  have len := (offsets raw run).2.1
  rw [←w] at len
  refine ⟨(gate_ok raw).mpr a,eq.trans out,w,?_,?_⟩
  · intro miss
    rw [eq] at miss
    have complete := (effects run).2.1.1
    rw [eof miss,List.append_nil] at complete
    exact (offsets raw run).1.trans (by rw [es,complete])
  · change b = (session i e p b source cs).pc.2 +
      (session i e p b source cs).handles.wr + Tight.overhead (session i e p b source cs).events
    rw [pc,len,es]
    rw [←eq] at cost
    exact cost

def serve (i : Image) (e : Engine) (p : Policy) (b : Nat) (source : Bytes)
    (q : Schedule) (credit : Nat) : Option Bytes :=
  let z := session i e p b source (script q credit 0)
  if z.pc.1 = .normal (.stop .ok) then some z.handles.output else none

theorem automatic (v : checked i = true) (word : b < 2^64) (raw : Representable p)
    (e source q credit ys) :
    serve i e p b source q credit = some ys ↔
    StreamController.service i e p b source q credit = some ys := by
  obtain ⟨u,go⟩ : ∃ o, StreamController.drive i e p b source (script q credit 0) = some o := by
    simp [StreamController.drive,v,word]
  rw [serves go]
  simp only [serve]
  split
  next ok =>
    have done := (succeeds _).mp ((congrArg Prod.fst (history raw go).1).symm.trans ok)
    simp [done,(success raw go ok).2.1,eq_comm]
  next no =>
    have bad : u.record.report.result ≠ .normal (.stop .ok) := by
      intro h; apply no
      exact (congrArg Prod.fst (history raw go).1).trans ((succeeds _).mpr h)
    simp [bad]

theorem complete (v : checked i = true) (word : b < 2^64)
    (e : Engine) (source : Bytes) (credit : Nat) :
    (∀ p q, Representable p → gate p →
      serve i e p b source q credit = some (through source)) ↔
      Sharp.slots source .start ≤ credit ∧ Sharp.charge source ≤ b := by
  constructor
  · intro all
    have raw : Representable Tight.singleton := by unfold Representable; decide +kernel
    have one := (automatic v word raw ..).mp
      (all _ Simultaneous.service raw ((gate_ok raw).mpr Tight.issued))
    obtain ⟨r,h,done⟩ := ((predicted v word Tight.issued ..).mp one).2
    obtain ⟨ok,paid⟩ := (success_iff h).mp done
    simp only [Tight.no_cancel ok,Tight.unit_cost ok rfl,Sharp.output Tight.issued ok,through_lf] at paid
    simp only [replay,StreamLine.session,if_pos Tight.issued,beginRun] at ok
    refine ⟨Sharp.minimum Tight.issued (v:={}) (t:=.start) rfl ok,?_⟩
    unfold Sharp.charge
    by_cases hit : 10 ∈ source <;> simp only [hit,if_true,if_false] at * <;> omega
  · intro enough p q raw yes
    exact (automatic v word raw ..).mpr ((Sharp.per_input v word e source credit).mpr
      enough p q ((gate_ok raw).mp yes))

end StreamCursor
