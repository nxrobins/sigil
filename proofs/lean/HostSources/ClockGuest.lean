import HostSources.Bytes

namespace HostSources
open KeyValue (Input Resource Space pack grow paste)
open Stamp (Event)

def Ready (i : Input) := i.exports = true ∧ i.bump ≤ i.memory.length ∧ i.bump < 2147483648
def Room (i : Input) (r : Resource) := Space i r (i.bump+8) ∧ r.canBump = true

structure StampResult where
  reading : Reading
  actions : List Event
  after : Input
  result : Option Nat
  deriving DecidableEq, Repr

/-- The timestamp has been read before alloc can trap. The eight
    in-bounds store8s need no further host copy operation. -/
def allocate (i : Input) (r : Resource) (t : Reading)
    (events : List Event) (v : Nat) : StampResult :=
  if Space i r (i.bump+8) then
    let bytes := grow i (i.bump+8)
    if r.canBump then
      ⟨t,events,⟨events.foldl Stamp.update bytes,i.bump+8,i.exports⟩,some v⟩
    else ⟨t,events.take 2,{i with memory := bytes},none⟩
  else ⟨t,events.take 2,i,none⟩

def runClock (g : Grants) (i : Input) (r : Resource) (w : Wall) (a b : UInt64) :
    Option StampResult := do
  let t := clock g w
  let (es,v) ← Stamp.run a b t.raw.toUInt64 (UInt32.ofNat i.bump)
  return allocate i r t es v

def expectedStamp (t : Reading) (i : Input) (r : Resource) : StampResult :=
  let xs := little t.raw.toUInt64
  let head := [Event.sample,.allocate 8]
  if Space i r (i.bump+8) then
    let grown := grow i (i.bump+8)
    if r.canBump then
      ⟨t,head ++ Stamp.writes i.bump xs,
        ⟨paste grown i.bump xs,i.bump+8,i.exports⟩,some (pack i.bump 8).toNat⟩
    else ⟨t,head,{i with memory := grown},none⟩
  else ⟨t,head,i,none⟩

theorem stamp_exact {i} (ready : Ready i) (g r w a b) :
    runClock g i r w a b = some (expectedStamp (clock g w) i r) := by
  have ptr : (UInt32.ofNat i.bump).toNat = i.bump := by
    have := ready.2.2
    rw [UInt32.toNat_ofNat']; omega
  have low : (UInt32.ofNat i.bump).toNat < 2147483648 := by rw [ptr]; exact ready.2.2
  let xs := little (clock g w).raw.toUInt64
  have ok : i.bump + xs.length ≤ (grow i (i.bump+8)).length := by
    rw [KeyValue.grown,eight]
    exact (KeyValue.rounded ..).2.1
  rw [runClock,Stamp.instructions _ _ _ _ low,ptr]
  simp only [Option.bind_eq_bind,Option.bind,pure,allocate,expectedStamp]
  split
  · split
    · simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,Stamp.update]
      rw [Stamp.installed _ _ _ ok]
    · rfl
  · rfl

def clockBytes (i : Input) (x : StampResult) :=
  (x.after.memory.drop i.bump).take 8

theorem stamp_success {i r} (ready : Ready i) (room : Room i r) (t) :
    let y := expectedStamp t i r
    y.reading = t ∧ y.result = some (pack i.bump 8).toNat ∧
    y.after.bump = i.bump+8 ∧ clockBytes i y = little t.raw.toUInt64 ∧
    y.after.memory.take i.bump = i.memory.take i.bump ∧
    y.after.memory.drop (i.bump+8) = (grow i (i.bump+8)).drop (i.bump+8) := by
  let xs := little t.raw.toUInt64
  let u := {r with canCopy := true}
  have ok : KeyValue.Enough i u xs := by
    refine ⟨by rw [eight]; decide,?_,room.2,rfl⟩
    rw [eight]; exact room.1
  obtain ⟨pre,val,post,_⟩ := KeyValue.placement ok ready.2.1
  rw [KeyValue.delivered ok,eight] at pre val post
  simp only [expectedStamp,if_pos room.1,room.2,if_true]
  exact ⟨trivial,trivial,trivial,val,pre,post⟩

theorem stamp_trap {i r} (short : ¬Room i r) (t) :
    let y := expectedStamp t i r
    y.reading = t ∧ y.result = none ∧ y.actions = [.sample,.allocate 8] ∧
    (y.after = i ∨ y.after = {i with memory := grow i (i.bump+8)}) := by
  by_cases h : Space i r (i.bump+8)
  · have no : r.canBump ≠ true := fun yes => short ⟨h,yes⟩
    simp [expectedStamp,h,no]
  · simp [expectedStamp,h]

theorem stamp_collision {i r} (ready : Ready i) (room : Room i r) (w) :
    let a := clock {time := [some (-403)]} w
    let b := clock {} w
    a.log ≠ b.log ∧ clockBytes i (expectedStamp a i r) =
      clockBytes i (expectedStamp b i r) := by
  refine ⟨ambiguous.2,?_⟩
  rw [(stamp_success ready room _).2.2.2.1,(stamp_success ready room _).2.2.2.1]
  rfl

end HostSources
