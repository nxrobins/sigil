import ReadHelpers.Capacity

namespace ReadHelpers.Output
open ReadRuntime
variable {c : Config}

/-- Success for a supplied configuration, before projection to the CSV domain. -/
def possible (c : Config) : Prop :=
  ∃ effect value trace, execute c = some ⟨.packed effect value,trace⟩

def allowedToSet (c : Config) : Prop :=
  let k := c.bump + c.length
  k < CsvRead.word ∧ (k ≤ c.arena.size ∨ (k ≤ c.budget ∧ c.arena.growOK = true))

theorem writeIff (hp : c.bump < CsvRead.word) (hn : c.length < CsvRead.word) :
    possible c ↔ allowedToSet c ∧ c.arena.setOK ∧ c.arena.copyOK := by
  unfold possible
  rw [complete hp hn]
  simp only [normal,finish,allowedToSet]
  repeat' split
  all_goals simp_all <;> omega

theorem visitGrowIff (hp : c.bump < CsvRead.word) (hn : c.length < CsvRead.word) :
    (∃ result, execute c = some result ∧ (3,10) ∈ result.blocks) ↔
      c.bump + c.length < CsvRead.word ∧ c.arena.size < c.bump+c.length ∧ c.bump+c.length ≤ c.budget := by
  rw [complete hp hn]
  simp only [Option.some.injEq,exists_eq_left',normal,finish]
  repeat' split
  all_goals simp_all [tooBig,noRoom,noGrow,noSet,noCopy,delivered,reserved,transfer,
    carry,increase,budget,room,enter,assign,atFn] <;> omega

theorem noHook : ∀ x ∈ routes, (0,8) ∉ x := by
  simp [routes]
  decide

theorem noDiagnostics (hp : c.bump < CsvRead.word) (hn : c.length < CsvRead.word)
    {result} {fuel} (done : execute c fuel = some result) : (0,8) ∉ result.blocks := by
  rw [threshold hp hn] at done
  split at done
  · cases done; exact noHook _ (covered c)
  · contradiction

def demand (c : Config) := (c.bump+c.length+65535) / 65536

/-- The effective ceiling includes page rounding when the host accepts growth
    precisely up to both configured limits. The execution result above
    also holds when a grow within the limits fails. -/
theorem limiter (hp : c.bump < CsvRead.word) (hn : c.length < CsvRead.word)
    (cap : Nat) (installed : c.arena.pages ≤ cap)
    (within : c.arena.size ≤ c.budget)
    (growth : c.arena.size < c.bump+c.length →
      (c.arena.growOK = true ↔ demand c ≤ cap ∧ demand c ≤ c.budget / 65536)) :
    possible c ↔ c.bump + c.length < CsvRead.word ∧
      demand c ≤ cap ∧ demand c ≤ c.budget / 65536 ∧ c.arena.setOK ∧ c.arena.copyOK := by
  rw [writeIff hp hn, allowedToSet]
  by_cases fit : c.bump+c.length ≤ c.arena.size
  · have left : demand c ≤ cap := by
      unfold demand
      simp only [Arena.size,page] at fit
      omega
    have right : demand c ≤ c.budget/65536 := by
      unfold demand
      simp only [Arena.size,page] at fit within
      omega
    simp [fit,left,right]
  · rw [growth (Nat.lt_of_not_ge fit)]
    have h : demand c ≤ c.budget / 65536 → c.bump + c.length ≤ c.budget := by
      unfold demand; omega
    simp only [fit,false_or]
    constructor
    · rintro ⟨⟨small,_,a,b⟩,t⟩
      exact ⟨small,a,b,t⟩
    · rintro ⟨small,a,b,t⟩
      exact ⟨⟨small,h b,a,b⟩,t⟩

end ReadHelpers.Output
