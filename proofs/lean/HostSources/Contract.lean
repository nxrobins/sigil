import HostSources.ClockGuest
import HostSources.Session

namespace HostSources
open KeyValue (Input)

inductive Outcome where
  | invalid
  | time (out : StampResult)
  | random (out : Reply)
  deriving DecidableEq, Repr

/-- Image mismatch is outside this proof. Invalid grants decline
    before entering any tool. The ordinary v9 gate is a prerequisite. -/
def invoke (image : FileWrite.Image) (t : Tool) (g : Grants) (i : Input)
    (p n : Int32) (wall : Wall) (u v : Service) : Option Outcome := do
  if image ≠ template t then none else
  if !valid g then return .invalid
  match t with
  | .clock => return .time (← runClock g i v.resource wall p.toUInt32.toUInt64 n.toUInt32.toUInt64)
  | .draw => return .random (← runRandom t p n i (choose g.random) [v])
  | .next => return .random (← runRandom t p n i (choose g.random) [u,v])

def call (b : Bundle) (t : Tool) := invoke (b.atTool t) t

theorem identifies {b t} (h : check b = true) : b.atTool t = template t := by
  have eq : b = standard := of_decide_eq_true h
  subst b; cases t <;> rfl

theorem mismatched {image t} (neq : image ≠ template t) (g i p n w u v) :
    invoke image t g i p n w u v = none := by unfold invoke; rw [if_pos neq]

theorem refused {b g} (h : check b = true) (bad : valid g = false) (t i p n w u v) :
    call b t g i p n w u v = some .invalid := by
  simp [call,identifies h,invoke.eq_def,bad]

theorem exact_clock {b g i} (h : check b = true) (ok : valid g = true) (ready : Ready i)
    (p n w u v) :
    call b .clock g i p n w u v = some (.time (expectedStamp (clock g w) i v.resource)) := by
  simp [call,identifies h,invoke,ok,stamp_exact ready]

theorem exact_draw {b g} (h : check b = true) (ok : valid g = true) (i p n w u v) :
    call b .draw g i p n w u v = some (.random (answer [] (draw (choose g.random) i v n))) := by
  simp [call,identifies h,invoke,ok,single]

theorem exact_next {b g} (h : check b = true) (ok : valid g = true) (i p n w u v) :
    let first := draw (choose g.random) i u 1
    call b .next g i p n w u v =
      some (.random (answer [first] (draw first.next first.after v n))) := by
  simp [call,identifies h,invoke,ok,double]

def CorrectDraw (g : Grants) (i : Input) (before : List Request) (n : Int32) (v : Service)
    (y : Result) : Prop :=
  let current := resume (choose g.random) i before
  let k := current.1
  let m := current.2
  y = draw k m v n ∧ y.next = progress k n ∧
    (∀ j, j <+: y.log ↔ Permitted k m v n j) ∧
    (∀ j, j <+: y.log → Authorized g n j ∧
      (k = .denied ∨ ¬Allowed n → y.after = m ∧ y.next = k ∧
       ∀ e ∈ j, (∃ b, e = .enter b) ∨ (∃ z, e = .reply z))) ∧
    (Allowed n → EnoughFor m v.resource n.toInt.toNat →
      (∀ x, k = .fixed x → Delivered m (seeded x n.toInt.toNat) y) ∧
      (∀ xs, k = .live → v.entropy = .data xs →
         xs.length = n.toInt.toNat → Delivered m xs y))

theorem correct {g} (ok : valid g = true) (i before n v) :
    let pair := resume (choose g.random) i before
    CorrectDraw g i before n v (draw pair.1 pair.2 v n) := by
  refine ⟨rfl,progressed ..,fun j => ⟨every_cut,extendible⟩,
    fun j h => ⟨session_cut ok i before n v j h,no_provider (every_cut h)⟩,
    fun yes room => ⟨?_,?_⟩⟩
  · intro x mode; rw [mode]; exact draw_fixed yes room _
  · intro xs mode src full; rw [mode]; exact draw_live yes room src full

def CorrectReading (g : Grants) (w : Wall) (t : Reading) : Prop :=
  t = clock g w ∧
  (g.time = [] → t = ⟨[.enter false,.exit (-403)],-403⟩) ∧
  (∀ k x tail, g.time = List.replicate k none ++ some x :: tail → t.raw = x) ∧
  (g.time ≠ [] → (∀ x ∈ g.time, x = none) → t.raw = epoch w) ∧
  (∀ j, j <+: t.log →
    (Tick.request ∈ j → g.time ≠ [] ∧ ∀ x ∈ g.time, x = none) ∧
    (∀ z, Tick.observed z ∈ j → z = w ∧ [.enter true,.request,.observed z] <+: j) ∧
    (∀ z, Tick.exit z ∈ j → z = t.raw ∧ j = t.log))

theorem clock_law (g w) : CorrectReading g w (clock g w) :=
  ⟨rfl,fun h => clock_denied h w,fun _ _ _ h => by rw [clock_fixed h],
    fun ne no => by rw [clock_live ne no],fun _ p => clock_cut p⟩

def Meets (b : Bundle) : Prop :=
  (∀ g i p n w u v t, valid g = false → call b t g i p n w u v = some .invalid) ∧
  (∀ g i p n w u v, valid g = true → Ready i →
    let t := clock g w
    let reading := expectedStamp t i v.resource
    call b .clock g i p n w u v = some (.time reading) ∧ CorrectReading g w t ∧
    (Room i v.resource → reading.result = some (KeyValue.pack i.bump 8).toNat ∧
      clockBytes i reading = little t.raw.toUInt64) ∧
    (¬Room i v.resource → reading.result = none ∧ reading.actions = [.sample,.allocate 8])) ∧
  (∀ g i p n w u v, valid g = true →
    ∃ a one two,
      call b .draw g i p n w u v = some (.random (answer [] a)) ∧
      call b .next g i p n w u v = some (.random (answer [one] two)) ∧
      CorrectDraw g i [] n v a ∧ CorrectDraw g i [] 1 u one ∧ CorrectDraw g i [(1,u)] n v two)

theorem sound {b} (h : check b = true) : Meets b := by
  refine ⟨fun _ _ _ _ _ _ _ _ bad => refused h bad ..,?_,?_⟩
  · intro g i p n w u v ok ready
    refine ⟨exact_clock h ok ready ..,clock_law ..,?_,?_⟩
    · intro room
      have good := stamp_success ready room (clock g w)
      exact ⟨good.2.1,good.2.2.2.1⟩
    · intro short
      have bad := stamp_trap short (clock g w)
      exact ⟨bad.2.1,bad.2.2.1⟩
  · intro g i p n w u v ok
    exact ⟨_,_,_,exact_draw h ok ..,exact_next h ok ..,
      correct ok i [] n v,correct ok i [] 1 u,correct ok i [(1,u)] n v⟩

end HostSources
