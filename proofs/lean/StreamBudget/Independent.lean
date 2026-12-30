import RuntimeImports.Sequences

namespace StreamBudget.Independent
open RuntimeImports
open ReadRuntime (extra page)

variable {h : Heap} {a : Access} {n : Int32} {limit : Nat}

theorem space (ok : h.fits limit) (success : (plan h limit n a).success = true) :
    h.bump + n.toInt.toNat ≤ limit := by
  obtain ⟨_,_,_,_,b,size⟩ := allocated success
  rw [← b]
  exact Nat.le_trans size (fits (n:=n) (a:=a) ok).2.1

theorem admissible (ok : h.fits limit) :
    (plan h limit n a).success = true ↔
    0 ≤ n.toInt ∧ a.memory = true ∧ a.global = true ∧ a.setOK = true ∧
    h.bump + n.toInt.toNat ≤ limit ∧
    (h.size < h.bump + n.toInt.toNat →
      h.size + extra h.size (h.bump + n.toInt.toNat) * page ≤ limit ∧ a.growOK = true) := by
  constructor
  · intro success
    obtain ⟨nonneg,mem,g,set,_⟩ := allocated success
    have room := space ok success
    refine ⟨nonneg,mem,g,set,room,?_⟩
    intro small
    have lt : h.bump + n.toInt.toNat < CsvRead.word := by
      have upper := ok.2.2
      unfold ceiling at upper
      unfold CsvRead.word
      omega
    simp only [plan,mem,g,Int.not_lt.mpr nonneg,if_false,Bool.not_true,Bool.false_eq_true,
      Nat.not_le.mpr lt,Nat.not_le.mpr small,Nat.not_lt.mpr room,Bool.and_eq_true,decide_eq_true_eq] at success
    split at success
    · assumption
    · contradiction
  · rintro ⟨nonneg,m,g,set,room,grow⟩
    exact available nonneg m g set room ok.2.2 grow

theorem range_checked {s : State} (ok : s.valid limit) (stage : Stage) (budget : Nat) {p : Nat}
    (hit : reply stage budget s (step limit s (.alloc n a)) = .done (some p)) :
    p = s.heap.bump ∧ p < 2^31 ∧
    (after limit s (.alloc n a)).heap.bump = p + n.toInt.toNat := by
  have success : (plan s.heap limit n a).success = true := by
    cases z : (plan s.heap limit n a).success
    · cases stage <;> simp [reply,step,Event.ok,z] at hit
    · rfl
  simp [reply,step,Event.ok,success] at hit
  subst p
  have room := space ok.1 success
  have upper := ok.1.2.2
  unfold ceiling at upper
  exact ⟨rfl,by omega,(allocated success).2.2.2.2.1⟩

theorem ordered {n₁ n₂ : Int32} {s : State} {a₁ a₂ : Access}
    (v : s.valid limit) (stage : Stage) (budget p q : Nat)
    (first : reply stage budget s (step limit s (.alloc n₁ a₁)) = .done (some p))
    (second :
      let t := after limit s (.alloc n₁ a₁)
      reply stage budget t (step limit t (.alloc n₂ a₂)) = .done (some q)) :
    q = p + n₁.toInt.toNat ∧
    ∀ i, p ≤ i → i < p + n₁.toInt.toNat → i < q := by
  have left := range_checked v stage budget first
  have right := range_checked (preserved v (.alloc n₁ a₁)) stage budget second
  exact ⟨right.1.trans left.2.2,fun _ _ high => by rwa [right.1,left.2.2]⟩

theorem carry_twice {g : Heap} (larger : h.size ≤ g.size) (old : Cells) :
    carry g (carry h old) = carry h old := by
  funext i
  simp only [carry]
  split <;> first | rfl | split <;> first | rfl | omega

theorem no_rollback {k} (yes : plan h limit n a = .refused k) (grown : 0 < k) :
    h.size < (reserve h limit n a).size ∧ (reserve h limit n a).bump = h.bump ∧
    ∀ old, carry (reserve h limit n a) (carry h old) = carry h old := by
  have larger := (no_shrink h limit n a).2
  refine ⟨?_,?_,carry_twice larger⟩ <;> simp [reserve,yes,Route.commit,Route.pages,Route.success] <;> omega

def applyBytes (s : State) (xs : Cells) : List Event → Cells
  | [] => xs
  | e :: es => applyBytes (e.next s) (carry s.heap xs) es

theorem monotone (s : State) (e : Event) : s.heap.size ≤ (e.next s).heap.size := by
  cases e <;> simp [Event.next,Route.commit]

theorem all_bytes (s : State) (xs : Cells) (e : Event) (es : List Event) :
    applyBytes s xs (e :: es) = carry s.heap xs := by
  induction es generalizing s xs e with
  | nil => rfl
  | cons first more ih =>
    rw [applyBytes,ih]
    exact carry_twice (monotone _ _) _

def charges (ns : List Int32) := ns.map Request.debit
def price (ns : List Int32) := (ns.map fun x => x.toInt.toNat).sum

theorem debit_only (s : State) (l : Nat) (ns : List Int32) :
    (run l s (charges ns)).all Event.ok = true ↔ (∀ n ∈ ns, 0 ≤ n.toInt) ∧ price ns ≤ s.fuel := by
  induction ns generalizing s with
  | nil => simp [run,charges,price]
  | cons n ns ih =>
    change (run l s (.debit n :: charges ns)).all Event.ok = _ ↔ _
    simp only [run,step]
    by_cases neg : n.toInt < 0
    · simp [neg,Event.ok,Int.not_le.mpr neg]
    have nonneg := Int.not_lt.mp neg
    by_cases short : s.fuel < n.toInt.toNat
    · simp only [short,neg,if_true,if_false,Event.ok,List.all_cons,Bool.and_eq_true,Bool.false_eq_true,false_and,price,List.map_cons,List.sum_cons]
      constructor
      · intro h; contradiction
      · rintro ⟨_,bnd⟩; omega
    simp only [neg,short,if_false,List.all_cons,Event.ok,if_true,Bool.and_eq_true,true_and,
      Event.next,ih,List.forall_mem_cons,nonneg,price,List.map_cons,List.sum_cons]
    constructor
    · rintro ⟨nn,bnd⟩; exact ⟨nn,by omega⟩
    · rintro ⟨nn,bnd⟩; exact ⟨nn,by omega⟩

theorem debit_exact (s : State) (l : Nat) (ns : List Int32)
    (ok : (run l s (charges ns)).all Event.ok = true) :
    spent (run l s (charges ns)) = price ns := by
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨nn,room⟩ := (debit_only s l (n :: ns)).mp ok
    simp only [price,List.map_cons,List.sum_cons] at room
    have paid := (exact_debit l s n (nn n List.mem_cons_self) (by omega)).1
    change (run l s (.debit n :: charges ns)).all Event.ok = true at ok
    change spent (run l s (.debit n :: charges ns)) = _
    simp only [run,paid,Event.ok,if_true,List.all_cons,Bool.and_eq_true,true_and] at ok ⊢
    rw [spent,ih _ ok]
    simp [price,Event.cost]
end StreamBudget.Independent
