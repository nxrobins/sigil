import Functional.Wasm.Choices

namespace Functional.Wasm.Security
open Spec Spec.Context Spec.Instantiation

/-- Ordered host interactions, guest reads and the ABI result. A request
    carries the actual index and top argument. The rest of the operand
    stack is internal to the guest and retained by the CT observation. -/
inductive Packet where
  | request (address : Nat) (argument : Option Value)
  | payment
  | refused
  | read (address : Nat) (value : UInt8)
  | output (word : Word)
  | invalid
deriving DecidableEq, Repr

def packets (m q : Machine) : List Packet :=
  match current m with
  | .invoke a vs => [if m.credit = 0 then .refused else .payment,.request a vs.head?]
  | .load a =>
    match q.events with
    | .read _ v :: _ => [.read a v]
    | _ => [.invalid]
  | .lookup _ _ => []
  | .internal =>
    match q.phase with
    | .done (.returned v) => [.output v]
    | _ => []
  | .stopped | .malformed => [.invalid]

/-- Build the journal from the actual path with no reference to A0.
    A final pending request occurs once, even if there is no reply. -/
def journal (path : Nat → Machine) : Nat → List Packet
  | 0 => []
  | n+1 => packets (path n) (path (n+1)) ++ journal path n

def outstanding (m : Machine) : List Packet :=
  match current m with
  | .invoke a vs => [.request a vs.head?]
  | _ => []

def publicTrace (path : Nat → Machine) (n : Nat) :=
  (outstanding (path n) ++ journal path n).reverse

def expandEvents : List Event → List Packet
  | [] => []
  | .debit :: tr => .payment :: .request 0 (some (.i32 1)) :: expandEvents tr
  | .read a v :: tr => .read a v :: expandEvents tr
  | .returned v :: tr => .output v :: expandEvents tr
  | .control _ :: tr => expandEvents tr

theorem funded_edge {m q} (h : Boundary m q) (no : (readout q).1.refused = false) :
    packets m q ++ expandEvents m.events = expandEvents q.events := by
  unfold Boundary at h
  rw [packets]
  cases he : q.phase <;> rw [he] at h
  · rename_i ls t
    cases hc : current m <;> rw [hc] at h
    · rw [h.2]
      rfl
    · obtain ⟨_,v,events⟩ := h
      rw [events]
      rfl
    · rw [h.2.2.2]
      rfl
    · obtain ⟨rfl,⟨tail,rfl⟩,data⟩ := h
      cases e : m.credit <;> rw [e] at data
      · simp [readout,he,data.2.2] at no
      · rw [data.2.1]
        rfl
    · contradiction
    · contradiction
  · rename_i result
    cases result with
    | returned v => rw [h.1,h.2.2]; rfl
    | exhausted => simp [readout,he] at no
    | _ => contradiction
  · contradiction

theorem atom_no_trap {s i k vs ls f tr t ls' f' tr'}
    (step : Context.atom s i k vs ls f tr = .step t ls' f' tr') :
    (signals t).1 = false := by
  unfold Context.atom at step
  dsimp only at step
  split at step
  all_goals try unfold direct at step
  all_goals repeat' first | contradiction | (solve | cases step; rw [signals_pack]) |
    (solve | cases step; rfl) | split at step

theorem enters_trap {w t ls f tr u ls' f' tr'}
    (d : Derives w t ls f tr u ls' f' tr')
    (before : (signals t).1 = false) (after : (signals u).1 = true) :
    ∃ a vs, command t = .invoke a vs := by
  induction d with
  | instruction step => rw [atom_no_trap step] at after; contradiction
  | host => exact ⟨_,_,rfl⟩
  | block | loop => simp only [signals,signals_pack] at after; contradiction
  | values | branch => rw [signals_pack] at after; contradiction
  | descend _ ih => exact ih before after
  | _ => contradiction

theorem refused_command {m : Machine} (live : ∃ ls t, m.phase = .frame ls t)
    (refused : (readout m).1.refused = true) : current m = .internal := by
  have go (t : Term) (h : (signals t).1 = true) : command t = .internal := by
    induction t with
    | label _ _ ih => exact ih h
    | trap => rfl
    | _ => contradiction
  obtain ⟨ls,t,he⟩ := live
  rw [readout,he] at refused
  rw [current,he]
  exact go t refused

def finishedPackets (obs : Schedule.Notice) :=
  if obs.refused then .refused :: .request 0 (some (.i32 1)) :: expandEvents obs.events
  else expandEvents obs.events

theorem event_edge {s m q} (d : FrameRule s m q) (h : Boundary m q) :
    packets m q ++ finishedPackets (readout m).1 = finishedPackets (readout q).1 := by
  by_cases prev : (readout m).1.refused = true
  · have frozen := frozen_readout prev (frame_step d)
    have live : ∃ ls t, m.phase = .frame ls t := by cases d <;> exact ⟨_,_,rfl⟩
    have noOutput : packets m q = [] := by
      rw [packets,refused_command live prev]
      rw [← frozen] at prev
      cases eq : q.phase with
      | done result =>
        rw [readout,eq] at prev
        cases result <;> first | rfl | contradiction
      | _ => rfl
    rw [noOutput,frozen,List.nil_append]
  have clean := Bool.eq_false_iff.mpr prev
  by_cases next : (readout q).1.refused = true
  · rw [finishedPackets,finishedPackets,if_neg prev,if_pos next]
    cases d with
    | descend step =>
      obtain ⟨a,vs,req⟩ := enters_trap step clean next
      change Effect (command _) _ _ _ _ _ at h
      rw [req] at h
      obtain ⟨rfl,⟨tail,rfl⟩,response⟩ := h
      rename_i t u ls f tr ls' f' tr'
      rw [packets]
      have command_eq : current ⟨.frame ls t,f,tr⟩ = .invoke 0 (.i32 1 :: tail) := req
      rw [command_eq]
      cases f with
      | zero =>
        obtain ⟨_,rfl,_⟩ := response
        rfl
      | succ =>
        have : (signals u).1 = false := response.2.2
        change (signals u).1 = true at next
        rw [this] at next
        contradiction
    | _ => contradiction
  · have ok := Bool.eq_false_iff.mpr next
    rw [finishedPackets,finishedPackets,if_neg prev,if_neg next]
    exact funded_edge h ok

theorem path_journal {s xs b path n} (p : RunsByRules s xs b path n)
    (safe : SafePath s xs b path n) (i : Nat) (hi : i ≤ n) :
    journal path i = finishedPackets (readout (path i)).1 := by
  induction i with
  | zero =>
    rw [p.1,journal,readout,startAt]
    simp [signals,signals_pack,finishedPackets,expandEvents]
  | succ i ih =>
    rw [journal,ih (by omega)]
    exact event_edge (p.2 i hi) (safe.edges i hi)

theorem paid_journal {s xs b path n} (funded : need s xs ≤ b)
    (hx : xs.size ≤ 4096) (p : RunsByRules s xs b path n) (safe : SafePath s xs b path n) :
    ∀ i ≤ n, journal path i = expandEvents (path i).events := by
  intro i hi
  have no : (readout (path i)).1.refused ≠ true := by
    intro yes
    obtain ⟨a,eq⟩ := source_at (rule_agreement s xs hx b) (shorten p hi)
    rw [eq] at yes
    exact (Nat.not_lt_of_ge funded) ((Schedule.refusals s xs hx b).1.1.mp ⟨a,yes⟩)
  rw [path_journal p safe i hi,finishedPackets,if_neg no]
  rfl

open Catalogue

def Success (s : Subject) (xs : Array UInt8) (b : Nat) (path : Nat → Machine) (n : Nat) :=
  RunsByRules s xs b path n ∧ ∃ v, (path n).phase = .done (.returned v)

def successEvents (s : Subject) (xs : Array UInt8) : List Event :=
  match s with
  | .echo => [.returned (Pilot.packed xs.size)]
  | .line _ => Pilot.finalTrace xs

/-- Public state of a finished invocation. The final frame has gone.
    Compare all guest memory, globals and the table, the return, actual
    amount paid, ordered effects and output. Residual grant amounts are
    accounted separately because callers may supply different budgets. -/
structure PublicView where
  page : Nat → Option UInt8
  globals : List Nat
  tables : List Table
  phase : Phase
  spent : Nat
  events : List Event
  interactions : List Packet
  bytes : Option (Array UInt8)

def publicView (s : Subject) (xs : Array UInt8) (b : Nat) (path : Nat → Machine) (n : Nat) :
    PublicView :=
  let w := staged (body s) xs
  let m := path n
  ⟨Context.memory w,w.globals,w.tables,m.phase,b - m.credit,m.events,publicTrace path n,
    match m.phase with
    | .done (.returned v) => unpackResult xs v
    | _ => none⟩

def projection (s : Subject) (xs : Array UInt8) : PublicView :=
  ⟨page xs,[1024,base+xs.size],[⟨1,[some 8]⟩],.done (.returned (Pilot.packed (outputBytes s xs).size)),
   need s xs,successEvents s xs,(expandEvents (successEvents s xs)).reverse,some (outputBytes s xs)⟩

theorem complete_success {s w req xs b path n} (a : Authority s w req xs b)
    (p : Success s xs b path n) :
    need s xs ≤ b ∧ (path n).events = successEvents s xs ∧
    (path n).credit + need s xs = b := by
  obtain ⟨run,v,ok⟩ := p
  have paid := ((a.every _ _ run).returned n (Nat.le_refl _) v ok).1
  have endp : Halted (staged (body s) xs) (path n) := by
    rintro ⟨q,d⟩
    generalize path n = m at *
    cases d <;> contradiction
  obtain ⟨_,_,_,_,_,finish⟩ := a.model.rules.executions path n run
  refine ⟨paid,?_⟩
  rw [(finish endp).2]
  cases s with
  | echo => exact ⟨rfl,rfl⟩
  | line l =>
    change Pilot.cost xs ≤ b at paid
    rw [expected,answer,if_pos paid]
    exact ⟨rfl,Nat.sub_add_cancel paid⟩

theorem success_projection {s w req xs b path n} (hx : xs.size ≤ 4096)
    (a : Authority s w req xs b) (p : Success s xs b path n) :
    publicView s xs b path n = projection s xs := by
  obtain ⟨funded,events,balance⟩ := complete_success a p
  obtain ⟨run,v,ok⟩ := p
  have safe := a.every _ _ run
  have value := safe.returned n (Nat.le_refl _) v ok
  have eq := paid_journal funded hx run safe n (Nat.le_refl _)
  have spent : b - (path n).credit = need s xs := by omega
  have clean : outstanding (path n) = [] := by rw [outstanding,current,ok]
  have mem : Context.memory (staged (body s) xs) = page xs := placed_page xs
  unfold publicView projection
  simp only [ok,publicTrace,clean,List.nil_append,eq,events,spent,mem,value.2.2.2.2.2]
  rw [value.2.1]
  rfl

theorem same_projection {s t} (eq : contract s = contract t) (xs : Array UInt8) :
    projection s xs = projection t xs := by
  cases s <;> cases t <;> first | rfl | contradiction

/-- All bytes of the admitted region and their length are Public.
    Success lengths and cooperative budgets are independently quantified.
    Equal visible output follows from the successful guest words and
    unpacking. No raw V9 label is reinterpreted. -/
def PublicAgreement (s t : Subject) (xs ys : Array UInt8) (b c : Nat) : Prop :=
  ∀ left right n k, Success s xs b left n → Success t ys c right k →
    publicView s xs b left n = publicView t ys c right k ∧
    (left n).credit + need s xs = b ∧ (right k).credit + need t ys = c ∧
    (b = c → left n = right k)

theorem public_agreement {s t w z req req' xs ys b c} (hx : xs.size ≤ 4096)
    (low : xs = ys) (eq : contract s = contract t)
    (a : Authority s w req xs b) (d : Authority t z req' ys c) :
    PublicAgreement s t xs ys b c := by
  subst ys
  intro left right n k l r
  have link := (success_projection hx a l).trans
    ((same_projection eq xs).trans (success_projection hx d r).symm)
  have balance := (complete_success a l).2.2
  have other := (complete_success d r).2.2
  refine ⟨link,balance,other,?_⟩
  intro same
  have fee : need s xs = need t xs := congrArg PublicView.spent (same_projection eq xs)
  have ph : (left n).phase = (right k).phase := congrArg PublicView.phase link
  have tr : (left n).events = (right k).events := congrArg PublicView.events link
  have credit : (left n).credit = (right k).credit := by omega
  cases l' : left n
  cases r' : right k
  rw [l',r'] at ph tr credit
  dsimp only at ph tr credit
  rw [ph,tr,credit]

end Functional.Wasm.Security
