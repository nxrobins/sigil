import HostOperations.Point
import HostEffects.Witness

namespace HostOperations
open ReadDisclosure

/-- Independent offline comparison. Neither the package nor a policy
    decision installs domains, issues a certificate or permits a run. -/
structure Package where
  joint : HostEffects.Bundle
  program : Program
  uses : List UInt8

def bound (b : Package) :=
  HostEffects.check b.joint && accepts b.program && decide (b.uses = table)

structure Linked (b : Package) : Prop where
  models : HostEffects.Model b.joint
  guest : accepts b.program = true
  identity : b.joint.csv = b.program.guest.previous.reader.guest
  operations : b.uses = table

variable {b : Package} {q : Policy} {x : Filter} {i : Input} {v : ReadProvider.Reply}

theorem linked : bound b = true ↔ Linked b := by
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq,HostEffects.sound]
  constructor
  · rintro ⟨⟨joint,program⟩,rows⟩
    refine ⟨joint,program,?_,rows⟩
    rw [ReadDisclosure.exact.mp program]
    exact CsvRead.only_original.mp joint.checked.csv
  · exact fun h => ⟨⟨h.models,h.guest⟩,h.operations⟩

theorem unique {c} (l : Linked b) (r : Linked c) : b = c := by
  have same := HostEffects.unique l.models.checked r.models.checked
  have code := (ReadDisclosure.exact.mp l.guest).trans (ReadDisclosure.exact.mp r.guest).symm
  have rows := l.operations.trans r.operations.symm
  cases b; cases c; congr

def memory (i : Input) := (ReadStartup.prepared i.config.writes i.request).memory
def world (i : Input) v := (i.host v).world i.request

theorem setup (ok : Valid b.program i v) : HostEffects.Placed i.request (memory i) i.budget := by
  have pos := (ReadStartup.placed (r:=i.request) (v.host i.arena)
    ok.ready.2.2.2.2.2.2.2.2.1).2
  exact ⟨pos.path,pos.fits,ok.budget⟩

theorem refinement (link : Linked b) (ok : Valid b.program i v) :
    i.run b.program =
      (CsvRead.replay b.joint.csv i.request (world i v) (memory i) i.budget).map
        ReadStartup.Result.guest ∧
    HostEffects.Failures b.joint i.request (world i v) (memory i) i.budget := by
  have placed := setup ok
  refine ⟨?_,link.models.outcomes _ _ _ _ placed ok.category⟩
  rw [CsvRead.exact (CsvRead.only_original.mp link.models.checked.csv)
    placed.path placed.space placed.word]
  exact ok.agree

def compareRead (b : Package) (q : Policy) (x : Filter) (i : Input) : Option View :=
  if bound b && compatible b.program q x.compiled then check b.program i x.mode else none

structure Run (b : Package) (q : Policy) (x : Filter) (i : Input)
    (v : ReadProvider.Reply) : Prop where
  link : Linked b
  covers : Covers b.program q x.compiled
  valid : Valid b.program i v

theorem read_iff {out} : compareRead b q x i = some out ↔
    ∃ v, Run b q x i v ∧ out = view x.mode (i.signal v) := by
  unfold compareRead
  split
  next yes =>
    rw [Bool.and_eq_true,linked,permissions] at yes
    rw [ReadDisclosure.checked]
    exact ⟨fun ⟨v,ok,eq⟩ => ⟨v,⟨yes.1,yes.2,ok⟩,eq⟩,
      fun ⟨v,run,eq⟩ => ⟨v,run.valid,eq⟩⟩
  next no =>
    rw [Bool.and_eq_true,linked,permissions] at no
    exact ⟨(by intro h; cases h),fun ⟨_,h,_⟩ => False.elim (no ⟨h.link,h.covers⟩)⟩

theorem refused {q x} (bad : ¬Linked b ∨ ¬Covers b.program q x.compiled) (i) :
    compareRead b q x i = none := by
  cases h : compareRead b q x i with
  | none => rfl
  | some out =>
    obtain ⟨_,ok,_⟩ := read_iff.mp h
    exact False.elim (bad.elim (· ok.link) (· ok.covers))

theorem default_closed (b x i) : compareRead b {} x i = none := by
  simp [compareRead,pending]

end HostOperations
