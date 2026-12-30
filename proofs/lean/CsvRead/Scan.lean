import CsvRead.Body

namespace CsvRead

/-- Independent output predicate. The first terminator is excluded, and
    the remainder of the record is irrelevant to the answer. -/
def header (xs : Bytes) := xs.takeWhile (fun b => b != 10 && b != 13)

def before (d : Reader) (xs : Bytes) := xs.takeWhile fun b => !hit d b

theorem physical_line (xs : Bytes) : before .csv xs = header xs := by
  have e : (fun b => !hit .csv b) = (fun b : UInt8 => b != 10 && b != 13) := by
    funext b
    simp [hit,Reader.sep,bne]
  rw [before,e]; rfl

def extent (d : Reader) (n i k : Nat) (xs : Bytes) :=
  if k = n then i + (before d xs).length else k

theorem keep_first (d n i k x xs) (lt : i < n) :
    extent d n (i+1) (record d n i k x) xs = extent d n i k (x::xs) := by
  by_cases free : k = n
  · cases h : hit d x <;>
      simp [extent,record,free,before,h,Nat.ne_of_lt lt] <;> omega
  · simp [extent,record,free]

def remember : Nat → Bytes → Reads
  | _,[] => []
  | a,x::xs => (a,x) :: remember (a+1) xs

/-- No load can happen at or beyond the first refused loop test. -/
def prediction (d : Reader) (p n i k b : Nat) (xs : Bytes) (rs : Reads) : Observation :=
  { stop := if xs.length < b then .result (packed p (extent d n i k xs)) else .exhausted
    spent := min (xs.length + 1) b
    reads := (remember (p+i) (xs.take b)).reverse ++ rs }

theorem successor (d p n i k b x xs rs) (lt : i < n) :
    (prediction d p n (i+1) (record d n i k x) b xs ((p+i,x)::rs)).paid =
      prediction d p n i k (b+1) (x::xs) rs := by
  simp [prediction, Observation.paid, remember, keep_first _ _ _ _ _ _ lt,
    Nat.add_assoc]
  omega

def Holds (mem : Memory) (a : Nat) (xs : Bytes) : Prop :=
  ∀ j x, xs[j]? = some x → mem (a+j) = some x

theorem loop_exact {p n i k b : Nat} {f : Frame} {mem : Memory} {rs : Reads}
    (d : Reader) (xs : Bytes) (base : p ≤ memoryLimit) (size : n ≤ fileLimit)
    (regs : Registers f p n i k rs) (bound : k ≤ n)
    (rest : i + xs.length = n) (present : Holds mem (p+i) xs) :
    loop d mem b f = some (prediction d p n i k b xs rs) := by
  induction xs generalizing i k f b rs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at rest
    subst i
    cases b with
    | zero => simp [loop, out_of_fuel _ _ regs, prediction, remember]
    | succ b =>
      have last : extent d n n k [] = k := by
        by_cases h : k = n <;> simp [extent,before,h]
      simp [loop, final_tick _ _ _ regs base (Nat.le_trans bound size), prediction, last, remember]
  | cons x xs ih =>
    cases b with
    | zero => simp [loop, out_of_fuel _ _ regs, prediction, remember]
    | succ b =>
      have lt : i < n := by simp only [List.length_cons] at rest; omega
      have here : mem (p+i) = some x := present 0 _ rfl
      have tail : Holds mem (p+(i+1)) xs := by
        intro j v h
        rw [show p+(i+1)+j = p+i+(j+1) by omega]
        exact present (j+1) _ (by simpa using h)
      have left : i+1+xs.length = n := by simp only [List.length_cons] at rest; omega
      have saved : record d n i k x ≤ n := by unfold record; split <;> omega
      obtain ⟨g,step,reg⟩ := iteration d b regs base size lt here
      have more := ih (b := b) reg saved left tail
      rw [loop,step]
      simp [more,successor _ _ _ _ _ _ _ _ _ lt]

def expected (d : Reader) (p b : Nat) (xs : Bytes) : Observation :=
  ⟨if xs.length < b then .result (packed p (before d xs).length) else .exhausted,
    min (xs.length+1) b, (remember p (xs.take b)).reverse⟩

theorem execution (d : Reader) (len b : Nat) {p : Nat} {m : Memory} {xs : Bytes}
    (base : p ≤ memoryLimit) (lim : xs.length ≤ fileLimit) (present : Holds m p xs) :
    guest d m len (packed p xs.length) b = some (expected d p b xs) := by
  obtain ⟨f,r,entry⟩ := initialize_frame d m len b base lim
  rw [entry,loop_exact d xs base lim r (Nat.le_refl _) (Nat.zero_add _) present]
  simp [prediction,extent,expected]

end CsvRead
