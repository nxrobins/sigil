import HostEffects.Profiles
import ReadRuntime.Mediation
import ReadProvider.Read

namespace HostOperations
open ReadRuntime

/-- Conservative shared-domain uses during one fs_read. Bits for reads
    and writes are separate. A use can be charged even on failure. -/
inductive Use where
  | file | guestIn | guestOut | handleIn | handleOut
  | log | resolve | change | grants
  deriving Repr, DecidableEq

def Use.code : Use → UInt8
  | .file => 0
  | .guestIn => 2
  | .guestOut => 3
  | .handleIn => 4
  | .handleOut => 5
  | .log => 7
  | .resolve => 8
  | .change => 9
  | .grants => 10

def Use.permitted (u : Use) :=
  match HostEffects.csvDomains[u.code.toNat / 2]? with
  | some (_,_,access) => access == 2 || access == u.code % 2
  | none => false

/-- Table order is part of the offline contract. The last row accounts
    for interference from outside the operation. Local control steps
    and releases of private temporaries have no shared use. The measure
    row includes a possible allocator inspection of size and bump, even
    if the allocator never grows or updates guest memory. -/
inductive Step where
  | call | canonicalize | resolved | check | read | received | bump | write | reply
  | exports | arguments | grantSnapshot | diagnostic | measure | grow | set | copy
  | releasePath | releaseBytes
  | ask | bytes | retry | error | abort | release | edit
  deriving Repr, DecidableEq

def steps : List Step :=
  [.call,.canonicalize,.resolved,.check,.read,.received,.bump,.write,.reply,
   .exports,.arguments,.grantSnapshot,.diagnostic,.measure,.grow,.set,.copy,
   .releasePath,.releaseBytes,.ask,.bytes,.retry,.error,.abort,.release,.edit]

def Step.uses : Step → List Use
  | .call | .exports | .arguments => [.guestIn]
  | .canonicalize | .resolved => [.resolve]
  | .grantSnapshot | .check => [.grants]
  | .read => [.resolve,.handleOut]
  | .received => [.file,.handleIn,.handleOut]
  | .bump | .write | .set | .copy => [.guestOut]
  | .measure => [.guestIn]
  | .grow => [.guestIn,.guestOut]
  | .reply | .releasePath | .releaseBytes => []
  | .diagnostic => [.log]
  | .ask | .bytes => [.file,.handleIn,.handleOut]
  | .retry | .error | .abort | .release => [.handleIn,.handleOut]
  | .edit => [.change]

def action : Action → Step
  | .model (.call _) => .call
  | .model (.canonicalize _) => .canonicalize
  | .model (.resolved _) => .resolved
  | .model (.check ..) => .check
  | .model (.read _) => .read
  | .model (.received _) => .received
  | .model (.bump ..) => .bump
  | .model (.write ..) => .write
  | .model (.reply _) => .reply
  | .exports => .exports
  | .arguments => .arguments
  | .grantSnapshot => .grantSnapshot
  | .diagnostic .. => .diagnostic
  | .measure _ => .measure
  | .grow .. => .grow
  | .set .. => .set
  | .copy .. => .copy
  | .releasePath => .releasePath
  | .releaseBytes => .releaseBytes

def provider : ReadProvider.IO.Op → Step
  | .ask _ => .ask
  | .bytes _ => .bytes
  | .retry => .retry
  | .error => .error
  | .abort => .abort
  | .release => .release

def table : List UInt8 :=
  [1,26] ++ steps.flatMap fun s => s.uses.length.toUInt8 :: s.uses.map Use.code

theorem inventory : steps.Nodup ∧ steps.length = 26 ∧
    (steps.flatMap Step.uses |>.map Use.code |>.eraseDups) =
      [2,8,10,5,0,4,3,7,9] := by decide +kernel

theorem declared (s : Step) : s ∈ steps ∧ ∀ u ∈ s.uses, u.permitted = true := by
  cases s <;> decide +kernel

theorem interference (s : Step) : Use.change ∈ s.uses ↔ s = .edit := by
  cases s <;> decide

theorem local_only (a) : Use.change ∉ (action a).uses := by
  rw [interference]
  cases a with
  | model e => cases e <;> simp [action]
  | _ => simp [action]

theorem scoped_io (op) : (provider op).uses = [.handleIn,.handleOut] ∨
    (provider op).uses = [.file,.handleIn,.handleOut] := by cases op <;> simp [provider,Step.uses]

def footprint (j : Journal) := j.flatMap fun a => (action a).uses

theorem monotone {j k} (early : j <+: k) : footprint j <+: footprint k := by
  obtain ⟨tail,rfl⟩ := early
  exact ⟨footprint tail,(List.flatMap_append ..).symm⟩

theorem all_steps (j : Journal) : ∀ u ∈ footprint j, u.permitted = true ∧ u ≠ .change := by
  intro u member
  obtain ⟨a,_,seen⟩ := List.mem_flatMap.mp member
  exact ⟨(declared _).2 u seen,fun eq => local_only a (eq ▸ seen)⟩

def metadata : List Use := [.guestIn,.resolve,.grants,.log]

theorem mediation {a} (safe : harmless a = true) : ∀ u ∈ (action a).uses, u ∈ metadata := by
  cases a with
  | model e => cases e <;> first | contradiction | simp only [action,Step.uses]; decide
  | _ => first | contradiction | simp only [action,Step.uses]; decide

theorem restricted {j} (safe : ∀ a ∈ j, harmless a = true) :
    ∀ u ∈ footprint j, u ∈ metadata := by
  intro u member
  obtain ⟨a,hit,seen⟩ := List.mem_flatMap.mp member
  exact mediation (safe _ hit) u seen

end HostOperations
