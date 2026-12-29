import StreamBudget.Chain

namespace StreamBudget.Completion
open RuntimeImports

/-- Count only full pages that fit in the actual byte budget. -/
def capacity (l : Nat) := (l / 65536)*65536

def usable (s : State) (l : Nat) :=
  s.valid l ∧ s.heap.bump ≤ s.heap.size ∧ s.heap.size % 65536 = 0

/-- The engine offers both exports and honors any in-budget growth
    and assignment. This does not assume the allocation fits. -/
def service : Request → Prop
  | .marker => True
  | .debit n => 0 ≤ n.toInt
  | .alloc n a => 0 ≤ n.toInt ∧ a.memory = true ∧ a.global = true ∧
    a.growOK = true ∧ a.setOK = true
  | .blocked _ => False

def charge : Request → Nat
  | .debit n => n.toInt.toNat
  | _ => 0

def bytes : Request → Nat
  | .alloc n _ => n.toInt.toNat
  | _ => 0

def total (f : Request → Nat) (qs : List Request) := (qs.map f).sum

variable {s : State} {l : Nat} {q : Request} {qs : List Request}

theorem room (u : usable s l) : s.heap.bump ≤ capacity l := by
  have a := u.2.1
  have b := u.2.2
  have c := u.1.1.2.1
  unfold capacity
  omega

theorem single (u : usable s l) (sv : service q) :
    (step l s q).ok = true ↔ charge q ≤ s.fuel ∧ s.heap.bump + bytes q ≤ capacity l := by
  have fit := room u
  cases q with
  | blocked op => exact False.elim sv
  | marker => simp [step,Event.ok,bytes,charge,fit]
  | debit n =>
    have nn : 0 ≤ n.toInt := sv
    simp only [charge,bytes,Nat.add_zero,fit,and_true,step,if_neg (Int.not_lt.mpr nn)]
    split
    next short => simp only [Event.ok,Bool.false_eq_true,Nat.not_le.mpr short]
    next ample => simp only [Event.ok, Nat.le_of_not_gt ample]
  | alloc n a =>
    obtain ⟨nn,m,g,grow,set⟩ := sv
    change (RuntimeImports.plan s.heap l n a).success = true ↔
      0 ≤ s.fuel ∧ s.heap.bump + n.toInt.toNat ≤ capacity l
    have page := u.2.2
    have size := u.1.1.2.1
    unfold capacity
    constructor
    · intro hit
      have z := (allocated hit).2.2.2.2
      have b := (fits (n:=n) (a:=a) u.1.1).2.1
      have aligned : (reserve s.heap l n a).size % 65536 = 0 := by
        simp only [reserve,Route.commit,ReadRuntime.page]
        omega
      omega
    · intro enough
      apply available nn m g set (by omega) u.1.1.2.2
      intro need
      refine ⟨?_,grow⟩
      simp only [ReadRuntime.extra,ReadRuntime.page]
      omega

theorem evolved (u : usable s l) (sv : service q) (hit : (step l s q).ok = true) :
    usable (after l s q) l ∧ (step l s q).cost = charge q ∧
    (after l s q).heap.bump = s.heap.bump + bytes q := by
  have v := preserved u.1 q
  cases q with
  | blocked op => exact False.elim sv
  | marker => exact ⟨u,rfl,rfl⟩
  | debit n =>
    have price := ((single u sv).mp hit).1
    obtain ⟨paid,next⟩ := exact_debit l s n sv price
    rw [next] at v
    rw [paid,next]
    exact ⟨⟨v,u.2⟩,rfl,rfl⟩
  | alloc n a =>
    have z := (allocated (n:=n) (a:=a) (h:=s.heap) (limit:=l) hit).2.2.2.2
    have aligned : (reserve s.heap l n a).size % 65536 = 0 := by
      have page := u.2.2
      simp only [reserve,Route.commit,ReadRuntime.page]
      omega
    exact ⟨⟨v,z.2,aligned⟩,rfl,z.1⟩

theorem completion (u : usable s l) (sv : ∀ q ∈ qs, service q) :
    (run l s qs).all Event.ok = true ↔
      total charge qs ≤ s.fuel ∧ s.heap.bump + total bytes qs ≤ capacity l := by
  induction qs generalizing s with
  | nil => simp [run,total,room u]
  | cons q qs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp sv
    have can := single u good
    simp only [run,List.all_cons,Bool.and_eq_true,total,List.map_cons,List.sum_cons]
    by_cases yes : (step l s q).ok = true
    · have ⟨next,cost,bump⟩ := evolved u good yes
      have paid := (progress l s q).1
      have enough := can.mp yes
      rw [if_pos yes]
      have inductionStep := ih next rest
      unfold after total at inductionStep
      unfold after at paid bump
      simp only [inductionStep,yes,true_and]
      omega
    · have no := mt can.mpr yes
      constructor
      · exact fun h => False.elim (yes h.1)
      · intro h; omega

theorem totals (u : usable s l) (sv : ∀ q ∈ qs, service q)
    (yes : (run l s qs).all Event.ok = true) :
    let es := run l s qs
    es.length = qs.length ∧ spent es = total charge qs ∧
    (post s es).heap.bump = s.heap.bump + total bytes qs := by
  induction qs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp sv
    simp only [run,List.all_cons,Bool.and_eq_true] at yes
    rw [if_pos yes.1] at yes
    obtain ⟨next,cost,bump⟩ := evolved u good yes.1
    have ⟨len,fee,ptr⟩ := ih next rest yes.2
    unfold after at len fee ptr bump
    simp only [run,yes.1,if_true,List.length_cons,len,spent,post,fee,cost,ptr,bump,
      total,List.map_cons,List.sum_cons,Nat.add_assoc,and_self]

theorem receipt {k : Chain.Config} {xs : List Chain.Input} {rs : List Record}
    (ok : Chain.accept canonical k s xs rs = true)
    (u : usable s k.limit) (fresh : s.fuel = k.budget)
    (sv : ∀ q ∈ Endpoint.actions (Chain.plan xs), service q) (price : Nat) :
    let qs := Endpoint.actions (Chain.plan xs)
    Probe.invoke k.limit k.budget s (Chain.plan xs) = [0,Int.ofNat price] ↔
      total charge qs ≤ k.budget ∧ s.heap.bump + total bytes qs ≤ capacity k.limit ∧
      total charge qs = price ∧ rs.length = xs.length := by
  have records := (Chain.exact.mp ok).2.2
  subst rs
  dsimp only
  rw [Endpoint.receipt u.1 fresh]
  constructor
  · rintro ⟨yes,fee⟩
    have ⟨fuel,size⟩ := (completion u sv).mp yes
    have ⟨len,cost,_⟩ := totals u sv yes
    refine ⟨fresh ▸ fuel,size,cost.symm.trans fee,?_⟩
    have h := congrArg List.length (Chain.events k s xs)
    rw [show Endpoint.events k.limit s (Chain.plan xs) =
      run k.limit s (Endpoint.actions (Chain.plan xs)) from rfl,len] at h
    simpa only [Chain.effects,List.length_map,Endpoint.actions,Chain.plan] using h
  · rintro ⟨fuel,size,fee,_⟩
    have yes := (completion u sv).mpr ⟨fresh.symm ▸ fuel,size⟩
    exact ⟨yes,(totals u sv yes).2.1.trans fee⟩

/-- Adequate resources alone force completion under the stated service
    assumptions. No successful run or accepted record is a premise. -/
theorem required (k : Chain.Config) (xs : List Chain.Input)
    (u : usable s k.limit) (fresh : s.fuel = k.budget)
    (sv : ∀ q ∈ Endpoint.actions (Chain.plan xs), service q) :
    let qs := Endpoint.actions (Chain.plan xs)
    (total charge qs ≤ k.budget ∧ s.heap.bump + total bytes qs ≤ capacity k.limit) ↔
      ∃ rs, Chain.accept canonical k s xs rs = true ∧ rs.length = xs.length ∧
        Probe.invoke k.limit k.budget s (Chain.plan xs) = [0,Int.ofNat (total charge qs)] ∧
        (post s (Chain.effects rs)).heap.bump = s.heap.bump + total bytes qs := by
  dsimp only
  constructor
  · rintro ⟨fuel,size⟩
    have ready : Chain.setup k s := ⟨u.1,Nat.le_of_eq fresh,show k.budget < 2^64 from fresh ▸ u.1.2⟩
    have ok : Chain.accept canonical k s xs (Chain.build k s xs) = true :=
      Chain.exact.mpr ⟨rfl,ready,rfl⟩
    have yes := (completion u sv).mpr ⟨fresh.symm ▸ fuel,size⟩
    have ⟨len,cost,bump⟩ := totals u sv yes
    have h := congrArg List.length (Chain.events k s xs)
    rw [show Endpoint.events k.limit s (Chain.plan xs) =
      run k.limit s (Endpoint.actions (Chain.plan xs)) from rfl,len] at h
    refine ⟨_,ok,?_,Endpoint.receipt u.1 fresh |>.mpr ⟨yes,cost⟩,?_⟩
    · simpa only [Chain.effects,List.length_map,Endpoint.actions,Chain.plan] using h
    · rw [Chain.events];exact bump
  · rintro ⟨rs,ok,_,hit,_⟩
    have enough := (receipt ok u fresh sv _).mp hit
    exact ⟨enough.1,enough.2.1⟩

end StreamBudget.Completion
