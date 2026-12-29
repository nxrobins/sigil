import StreamBudget.Cut

namespace StreamBudget.Tight
open StreamLine Functional.Pilot

/-- A clear read needs one extra debit to discover there is no next byte.
    This tally includes an EOF. Restrict the full tally to uncancelled
    histories, or take it on the prefix preceding cancellation. -/
def extra : Event → Nat
  | .commit _ (.read ..) xs => if 10 ∈ xs then 0 else 1
  | _ => 0

def overhead (es : List Event) := (es.map extra).sum
def paidBytes (v : View) := (through v.received).length
def hit (v : View) : Nat := if 10 ∈ v.received then 1 else 0
def eof (p : Policy) (v : View) : Nat := if v.lastRead = some (p.capacity,[]) then 1 else 0

structure Count (p : Policy) (v : View) (units clear : Nat) : Prop where
  exact : units = paidBytes v + clear
  empty : eof p v = 1 ↔ EndRead v
  high : clear + hit v ≤ paidBytes v + eof p v
  low : paidBytes v + eof p v * p.capacity ≤ (clear + hit v) * p.capacity
  disjoint : eof p v + hit v ≤ 1

theorem cost_exact (xs : Bytes) :
    cost xs.toArray = (through xs).length + (if 10 ∈ xs then 0 else 1) := by
  simp only [cost,firstLF,List.findIdx_toArray]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases z : x = 10
    · simp [through,z,List.findIdx_cons]
    · simp only [through,if_neg z,List.mem_cons,Ne.symm z,false_or,List.length_cons,List.findIdx_cons,
        show (x == 10) = false by simpa using z,cond_false]
      omega

variable {p : Policy} {v : View} {u c : Nat}

theorem read {n i cap xs} (before : Count p v u c)
    (yes : SafeEvent p v (.commit n (.read i cap) xs)) :
    Count p (record v (.read i cap) xs) (u + cost xs.toArray)
      (c + if 10 ∈ xs then 0 else 1) := by
  obtain ⟨⟨grant,_,_,rfl,positive,clean,waiting,_⟩,bound⟩ := yes
  change xs.length ≤ p.capacity at bound
  have h0 : eof p v = 0 := by
    have := mt before.empty.mp waiting
    unfold eof at *
    split at * <;> simp_all
  have h1 : hit v = 0 := if_neg clean
  have h2 := before.exact
  have h3 := before.high
  have h4 := before.low
  rw [h0,h1, Nat.zero_mul,Nat.add_zero,Nat.add_zero] at h4
  rw [h0,h1,Nat.add_zero,Nat.add_zero] at h3
  have h5 : through v.received = v.received := by
    simpa [through] using through_clear clean []
  simp only [paidBytes,h5] at h2 h3 h4
  have width : (through xs).length ≤ p.capacity := Nat.le_trans (through_prefix xs).length_le bound
  rw [cost_exact]
  constructor <;> simp only [paidBytes,eof,record,EndRead,hit,List.mem_append,clean,false_or,
    through_clear clean,List.length_append,Option.some.injEq,Prod.mk.injEq,true_and]
  · omega
  · simp
    exact ⟨fun hx => ⟨_,positive,rfl,hx⟩,fun ⟨_,_,_,hx⟩ => hx⟩
  · by_cases hx : xs = []
    · subst xs; simp [through];omega
    · have := List.length_pos_iff.mpr (through_nonempty hx)
      split <;> simp <;> omega
  · by_cases hx : xs = []
    · subst xs; simp [through,Nat.add_mul]; omega
    · by_cases k : 10 ∈ xs <;> simp [hx,k,Nat.add_mul] <;> omega
  · by_cases hx : xs = []
    · subst xs; simp
    · simp [hx]; split <;> omega

theorem snoc {e : Event} (before : Count p v u c)
    (yes : SafeEvent p v e) :
    Count p (note v e) (u + debit e) (c + extra e) := by
  cases e with
  | commit n op xs =>
    cases op with
    | read => exact read before yes
    | _ => exact ⟨before.1,before.2,before.3,before.4,before.5⟩
  | _ => exact before

theorem count {es : List Event} {s : State} (run : replay p es = some s) :
    Count p (view es) (debits es) (overhead es) := by
  rw [← List.reverse_reverse es] at run ⊢
  generalize es.reverse = ys at run ⊢
  induction ys generalizing s with
  | nil =>
    constructor <;> simp [eof,EndRead,hit,view,paidBytes,through,debits,overhead]
  | cons e rev ih =>
    rw [List.reverse_cons] at run ⊢
    obtain ⟨mid,h,_⟩ := split_run run
    have permitted := (secure run rev.reverse e [] rfl).1
    have more := snoc (ih h) permitted
    rw [view_snoc]
    simpa [overhead,debits] using more

theorem ledger {es : List Event} {s : State} (run : replay p es = some s) :
    debits es = (through (view es).received).length + overhead es ∧
    debits es ≤ 2 * (through (view es).received).length + 1 := by
  have ⟨balance,_,high,_,close⟩ := count run
  unfold paidBytes at *
  exact ⟨balance,by omega⟩

theorem success_cost {es : List Event} (run : replay p es = some (.stop .ok)) :
    debits es = (view es).written.length + overhead es ∧
    (if 10 ∈ (view es).written then
       debits es + 1 ≤ 2 * (view es).written.length ∧
         (view es).written.length ≤ (overhead es + 1) * p.capacity
     else
       debits es ≤ 2 * (view es).written.length + 1 ∧
         (view es).written.length + p.capacity ≤ overhead es * p.capacity) := by
  have ⟨balance,fact,high,low,close⟩ := count run
  obtain ⟨_,answer,finished⟩ := success run
  have hit' : hit (view es) = if 10 ∈ (view es).written then 1 else 0 := by
    simp only [answer,through_lf,hit]
  unfold paidBytes at *
  rw [← answer] at balance
  rw [← answer,hit'] at high low
  rw [hit'] at close
  refine ⟨balance,?_⟩
  split
  next h =>
    simp only [if_pos h] at high low close
    have no : eof p (view es) = 0 := by omega
    rw [no,Nat.zero_mul,Nat.add_zero] at low
    exact ⟨by omega,low⟩
  next h =>
    have yes := fact.mpr (finished h)
    simp only [if_neg h,yes,Nat.one_mul,Nat.add_zero] at high low
    exact ⟨by omega,low⟩

theorem unit_cost {es : List Event} (run : replay p es = some (.stop .ok))
    (unit : p.capacity = 1) :
    debits es = if 10 ∈ (view es).written then
      2 * (view es).written.length - 1 else 2 * (view es).written.length + 1 := by
  have ⟨exact,bounds⟩ := success_cost run
  rw [unit] at bounds
  by_cases h : 10 ∈ (view es).written <;> simp only [h,if_true,if_false,Nat.mul_one] at bounds ⊢ <;> omega

def singleton : Policy := ⟨17,19,some 17,some 19,1⟩

theorem issued : Granted singleton := by decide +kernel

theorem sharp (source : Bytes) (choices : Schedule) :
    let es := session singleton choices (2 * source.length + 4) source
    replay singleton es = some (.stop .ok) ∧
    (view es).written = through source ∧
    debits es = if 10 ∈ source then 2 * (through source).length - 1 else 2 * source.length + 1 := by
  obtain ⟨ok,_,out,_⟩ := required (source:=source) issued choices (Nat.le_refl _)
  refine ⟨ok,out,?_⟩
  simp only [unit_cost ok rfl,out,through_lf]
  split
  · rfl
  next h =>
    have eq : through source = source := by simpa [through] using through_clear h []
    rw [eq]

theorem witness (n : Nat) :
    let xs : Bytes := List.replicate n 0
    let es := session singleton (fun _ => {}) (2*n+4) xs
    replay singleton es = some (.stop .ok) ∧ (view es).written = xs ∧ debits es = 2*n+1 := by
  let xs : Bytes := List.replicate n 0
  have clean : 10 ∉ xs := by simp [xs]
  have full : through xs = xs := by simpa [through] using through_clear clean []
  have length : xs.length = n := List.length_replicate
  simpa only [if_neg clean,full,length] using sharp xs (fun _ => {})

open StreamBudget (price cut shortage)

def active : List Event → List Event
  | [] => []
  | e::es => if e = .cancel then [] else e::active es

theorem part (es : List Event) : active es <+: es := by
  induction es with
  | nil => exact List.prefix_rfl
  | cons e es ih =>
    rw [active];split
    · simp
    · exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩

theorem active_cost (es) : price es = debits (active es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [price,active,ih]
    split
    · rfl
    · simp [debits]

theorem charging {es s} (run : replay p es = some s) :
    price es = (through (view (active es)).received).length + overhead (active es) ∧
    price es ≤ 2 * (through (view (active es)).received).length + 1 := by
  have ⟨tail,eq⟩ := part es
  rw [active_cost]
  rw [← eq] at run
  obtain ⟨_,h,_⟩ := split_run run
  exact ledger h

theorem no_cancel {es} (run : replay p es = some (.stop .ok)) : price es = debits es := by
  have absent : Event.cancel ∉ es := by
    intro bad
    obtain ⟨pre,tail,rfl⟩ := List.append_of_mem bad
    have no := StreamLine.cancelled run
    contradiction
  simpa [price] using StreamBudget.clean absent []

theorem unit_required (n : Nat) (b : Nat) :
    let xs : Bytes := List.replicate n 0
    let es := session singleton (fun _ => {}) (2*n+4) xs
    shortage b (cut b es) = false ↔ 2*n+1 ≤ b := by
  obtain ⟨run,_,cost⟩ := witness n
  rw [← cost,← no_cancel run]
  simp only [← Bool.not_eq_true,StreamBudget.cutoff,Nat.not_lt]

theorem uniform (n b : Nat) :
    (∀ q choices xs, xs.length = n →
      shortage b (cut b (session q choices (2*n+4) xs)) = false) ↔ 2*n+1 ≤ b := by
  constructor
  · intro works
    exact (unit_required n b).mp (works singleton (fun _ => {}) _ List.length_replicate)
  · intro enough q choices xs size
    simp only [← Bool.not_eq_true,StreamBudget.cutoff,Nat.not_lt]
    refine Nat.le_trans (StreamBudget.upper _) ?_
    rw [session]
    split
    · have ok := affordable q choices (2*n+4) 0 xs .start
      simp only [reserve,size] at ok
      exact Nat.le_trans ok enough
    · exact Nat.zero_le _

end StreamBudget.Tight
