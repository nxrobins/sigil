import RuntimeImports.Registry

namespace RuntimeImports
open ReadRuntime (extra page)
open CsvRead (word)

abbrev ceiling : Nat := 1073741824

structure Heap where
  bump : Nat
  size : Nat
  deriving DecidableEq, Repr

def Heap.fits (h : Heap) (limit : Nat) : Prop :=
  h.bump < word ∧ h.size ≤ limit ∧ limit ≤ ceiling

/-- The lookup flags include missing or wrong external kinds. A present
    global must contain an i32. Growth may still be refused by the engine. -/
structure Access where
  memory : Bool
  global : Bool
  growOK : Bool
  setOK : Bool
  deriving DecidableEq, Repr

inductive Route where
  | negative | memory | global | overflow | budget | growth
  | refused (pages : Nat)
  | reserved (pages : Nat)
  deriving DecidableEq, Repr

def Route.pages : Route → Nat
  | .refused k | .reserved k => k
  | _ => 0

def Route.success : Route → Bool
  | .reserved _ => true
  | _ => false

def Route.commit (r : Route) (h : Heap) (n : Nat) : Heap :=
  ⟨if r.success then h.bump + n else h.bump, h.size + r.pages * page⟩

def assign (a : Access) (k : Nat) :=
  if a.setOK then Route.reserved k else Route.refused k

def plan (h : Heap) (limit : Nat) (n : Int32) (a : Access) : Route :=
  let stop := h.bump + n.toInt.toNat
  if n.toInt < 0 then .negative
  else if !a.memory then .memory
  else if !a.global then .global
  else if word ≤ stop then .overflow
  else if stop ≤ h.size then assign a 0
  else if limit < stop then .budget
  else
    let k := extra h.size stop
    if h.size + k*page ≤ limit && a.growOK then assign a k else .growth

def reserve (h limit n a) := (plan h limit n a).commit h n.toInt.toNat

variable {h : Heap} {limit : Nat} {a : Access} {n : Int32}

theorem minimum (need : h.size < h.bump + n.toInt.toNat) :
    let stop := h.bump + n.toInt.toNat
    let k := extra h.size stop
    0 < k ∧ h.size + (k-1)*page < stop ∧ stop ≤ h.size + k*page :=
  ReadRuntime.roundup need

theorem no_shrink (h l n a) :
    h.bump ≤ (reserve h l n a).bump ∧ h.size ≤ (reserve h l n a).size := by
  simp only [reserve,Route.commit]
  split <;> omega

theorem fits (ok : h.fits limit) : (reserve h limit n a).fits limit := by
  unfold Heap.fits at ok ⊢
  simp only [reserve,Route.commit,plan,assign,Bool.and_eq_true,decide_eq_true_eq]
  (repeat' split) <;> simp_all [Route.pages,Route.success] <;> omega

theorem allocated (ok : (plan h limit n a).success = true) :
    0 ≤ n.toInt ∧ a.memory = true ∧ a.global = true ∧ a.setOK = true ∧
    (reserve h limit n a).bump = h.bump + n.toInt.toNat ∧
    (reserve h limit n a).bump ≤ (reserve h limit n a).size := by
  have rounded : h.size < h.bump + n.toInt.toNat →
      h.bump + n.toInt.toNat ≤ h.size + extra h.size (h.bump + n.toInt.toNat)*page :=
    fun need => (minimum (n:=n) (h:=h) need).2.2
  simp only [reserve,Route.commit,ok,if_true]
  revert ok
  simp only [plan,assign]
  (repeat' split) <;> simp only [Route.pages,Route.success,Bool.false_eq_true,false_implies, true_implies] <;> grind

theorem failure (err : (plan h limit n a).success = false) :
    (reserve h limit n a).bump = h.bump ∧
    ((reserve h limit n a).size = h.size ∨
      ∃ k, 0 < k ∧ plan h limit n a = .refused k ∧
        (reserve h limit n a).size = h.size + k*page) := by
  constructor
  · simp [reserve,Route.commit,err]
  · cases r : plan h limit n a with
    | reserved k => simp [r,Route.success] at err
    | refused k =>
      by_cases hk : k = 0
      · left; simp [reserve,r,Route.commit,Route.pages,hk]
      · right; exact ⟨k,Nat.pos_of_ne_zero hk,rfl,by rw [reserve,r];rfl⟩
    | _ => left; simp [reserve,r,Route.commit,Route.pages]

theorem available (size : 0 ≤ n.toInt) (m : a.memory = true)
    (g : a.global = true) (set : a.setOK = true)
    (room : h.bump + n.toInt.toNat ≤ limit) (small : limit ≤ ceiling)
    (grow : h.size < h.bump + n.toInt.toNat →
      h.size + extra h.size (h.bump + n.toInt.toNat)*page ≤ limit ∧ a.growOK = true) :
    (plan h limit n a).success = true := by
  have less : h.bump + n.toInt.toNat < word := by unfold ceiling at small;unfold word;omega
  simp only [plan,if_neg (Int.not_lt.mpr size),m,g,Bool.not_true,Bool.false_eq_true,
    if_false,if_neg (Nat.not_le.mpr less),if_neg (Nat.not_lt.mpr room),assign,set,if_true]
  split
  · rfl
  next large =>
    obtain ⟨fits,yes⟩ := grow (Nat.lt_of_not_ge large)
    rw [yes,decide_eq_true fits]; rfl

/-- The bytes after growth are interpreted by their original size. The
    host performs no payload stores during this operation. -/
abbrev Cells := Nat → UInt8
def carry (h : Heap) (old : Cells) : Cells :=
  fun i => if i < h.size then old i else 0

theorem contents (h limit n a old i) :
    (i < h.size → i < (reserve h limit n a).size ∧ carry h old i = old i) ∧
    (h.size ≤ i → i < (reserve h limit n a).size → carry h old i = 0) := by
  have mono := (no_shrink h limit n a).2
  unfold carry
  split <;> simp_all <;> omega

end RuntimeImports
