import Functional.Wasm.Deployment

namespace Functional.Wasm.Restart
open Catalogue Deployment

/-- A decoded and checked record. A bad version, checksum, type, path,
    length or ownership check contributes none. Domains are u256 labels. -/
structure Stamp where
  anchor : Bool
  key : Nat
  high : Nat

def recover (key floor : Nat) (anchor ledger : Option Stamp) : Option Nat :=
  match anchor, ledger with
  | some a, some l =>
    if a.anchor = true ∧ l.anchor = false ∧ 0 < key ∧ key < 2^256 ∧
        a.key = key ∧ l.key = key ∧ a.high = l.high ∧ floor ≤ a.high ∧ a.high < 2^64
      then some a.high else none
  | _, _ => none

theorem recover_iff {key floor g a l} :
    recover key floor a l = some g ↔
    0 < key ∧ key < 2^256 ∧ floor ≤ g ∧ g < 2^64 ∧
    a = some ⟨true,key,g⟩ ∧ l = some ⟨false,key,g⟩ := by
  cases a with
  | none => simp [recover]
  | some a =>
    cases l with
    | none => simp [recover]
    | some l =>
      cases a
      cases l
      simp only [recover,Option.some.injEq,Stamp.mk.injEq]
      split <;> simp only [Option.some.injEq,reduceCtorEq] <;> grind

/-- Possible durable images of an interrupted reservation. Before the
    first sync only the anchor can be torn. Once it has synced, only the
    ledger can lag or be torn. Model torn records as failed decoding. -/
inductive WriteImage (k old next : Nat) : Option Stamp → Option Stamp → Prop where
  | unchanged : WriteImage k old next (some ⟨true,k,old⟩) (some ⟨false,k,old⟩)
  | first : WriteImage k old next none (some ⟨false,k,old⟩)
  | between : WriteImage k old next (some ⟨true,k,next⟩) (some ⟨false,k,old⟩)
  | second : WriteImage k old next (some ⟨true,k,next⟩) none
  | committed : WriteImage k old next (some ⟨true,k,next⟩) (some ⟨false,k,next⟩)

theorem interruption {key old next a l floor g} (newer : old < next)
    (cut : WriteImage key old next a l) (ok : recover key floor a l = some g) :
    g = old ∧ a = some ⟨true,key,old⟩ ∧ l = some ⟨false,key,old⟩ ∨
    g = next ∧ a = some ⟨true,key,next⟩ ∧ l = some ⟨false,key,next⟩ := by
  obtain ⟨_,_,_,_,ha,hl⟩ := recover_iff.mp ok
  cases cut <;> simp only [Option.some.injEq,Stamp.mk.injEq,reduceCtorEq] at * <;> grind

theorem recover_after_issue {key next a l floor g}
    (anchor : a = some (Stamp.mk true key next)) (ok : recover key floor a l = some g) :
    g = next ∧ l = some ⟨false,key,next⟩ := by
  obtain ⟨_,_,_,_,ha,hl⟩ := recover_iff.mp ok
  simp only [anchor,Option.some.injEq,Stamp.mk.injEq] at ha
  exact ⟨ha.2.2.symm,ha.2.2 ▸ hl⟩

/-- The storage assumption is on the anchor or an independent floor.
    A missing anchor never opens. Even a valid replay of both files
    cannot be detected if the operator also rolls back both safeguards. -/
def protectedBy (g floor : Nat) (a : Option Stamp) : Prop :=
  ∀ s, a = some s → g ≤ s.high ∨ g ≤ floor

theorem restored {key floor g a l h}
    (protect : protectedBy h floor a) (ok : recover key floor a l = some g) : h ≤ g := by
  obtain ⟨_,_,low,_,ha,_⟩ := recover_iff.mp ok
  exact (protect _ ha).elim id (fun le => Nat.le_trans le low)

/-- Only a fully synced and checked reservation counts as a reserve event.
    A crash before it returns can leave unchanged copies, disagreement,
    or a higher matched pair. The new process always starts offline.
    One writer at a time and loss of earlier process handles are premises. -/
inductive History {α : Type} (key : Nat) : Deployment.State α → Deployment.State α → Prop where
  | localRun {q r es} : Deployment.Path q es r → History key q r
  | reopen {q r s floor a l g es} : History key q r →
      protectedBy (watermark r) floor a → recover key floor a l = some g →
      Deployment.Path (.offline g) es s → History key q s

variable {α : Type} {key : Nat}

theorem high_mono {q r : Deployment.State α} (p : History key q r) : watermark q ≤ watermark r := by
  induction p with
  | localRun path => exact watermark_mono path
  | reopen _ protect ok path ih =>
    exact Nat.le_trans ih (Nat.le_trans (restored protect ok) (watermark_mono path))

theorem past {q : Deployment.State α} {g} (closed : retired g q) : g ≤ watermark q := by
  cases q <;> simp only [retired,watermark] at * <;> omega

theorem still_retired {q r : Deployment.State α} {g} (p : History key q r) (closed : retired g q) :
    retired g r := by
  induction p with
  | localRun path => exact retirement_persists path closed
  | reopen _ protect ok path ih =>
    exact retirement_persists path (Nat.le_trans (past ih) (restored protect ok))

theorem never_repeat {g} {d : Publication α} {ids}
    (p : History key (.offline g) (.live d ids)) : g < generation d :=
  still_retired (g := g) p (Nat.le_refl _)

theorem after_loss {q : Deployment.State α} {floor a l g} {d : Publication α} {ids}
    (protect : protectedBy (watermark q) floor a) (ok : recover key floor a l = some g)
    (p : History key (.offline g) (.live d ids)) : watermark q < generation d :=
  Nat.lt_of_le_of_lt (restored protect ok) (never_repeat p)

theorem reader {q : Deployment.State α} {last i d}
    (p : History key (.offline last) q) (owns : holds d i q) : Running d := by
  cases p with
  | localRun path => exact running path owns
  | reopen _ _ _ path => exact running path owns

theorem exhausted {d : Publication α} {ids}
    (p : History key (.offline (2^64-1)) (.live d ids)) : False := by
  have gt := never_repeat p
  have lt : generation d < 2^64 := by
    cases p with
    | localRun path | reopen _ _ _ path => exact (sound_path path trivial).1.1.1.2.1
  omega

theorem next_owner {last : Nat} {d : Publication α} {bytes fresh}
    (keyOk : 0 < key ∧ key < 2^256) (newer : last < generation d)
    (ok : install d bytes fresh) (i : Nat) :
    History key (.pending last) (.live d [i]) ∧ Running d := by
  have path := can_enter newer ok i
  have less : last < 2^64 := Nat.lt_trans newer ok.2.1.1.2.1
  refine ⟨.reopen (floor := last) (a := some ⟨true,key,last⟩) (l := some ⟨false,key,last⟩)
    (.localRun (.nil _)) (fun _ _ => Or.inr (Nat.le_refl _))
    (recover_iff.mpr ⟨keyOk.1,keyOk.2,Nat.le_refl _,less,rfl,rfl⟩) path,?_⟩
  exact running (i := i) path ⟨rfl,by simp⟩

structure Restartable (c : Contract) (w : Sections) : Prop where
  localProof : Deployable c w
  interrupted : ∀ {k old next a l floor g}, old < next →
    WriteImage k old next a l → recover k floor a l = some g →
    g = old ∧ a = some ⟨true,k,old⟩ ∧ l = some ⟨false,k,old⟩ ∨
    g = next ∧ a = some ⟨true,k,next⟩ ∧ l = some ⟨false,k,next⟩
  issued : ∀ {k next a l floor g}, a = some (Stamp.mk true k next) →
    recover k floor a l = some g → g = next ∧ l = some ⟨false,k,next⟩
  monotone : ∀ {β : Type} {k} {q r : Deployment.State β}, History k q r → watermark q ≤ watermark r
  retiredOnce : ∀ {β : Type} {k g} {q r : Deployment.State β},
    History k q r → retired g q → retired g r
  restart : ∀ {β : Type} {k} {q : Deployment.State β} {floor a l g} {d : Publication β} {ids},
    protectedBy (watermark q) floor a → recover k floor a l = some g →
    History k (.offline g) (.live d ids) → watermark q < generation d
  limit : ∀ {β : Type} {k} {d : Publication β} {ids},
    History k (.offline (2^64-1)) (.live d ids) → False
  current : ∀ {β : Type} {k last i d} {q : Deployment.State β},
    History k (.offline last) q → holds d i q → Running d
  start : ∀ {β : Type} {k last} (d : Publication β), 0 < k ∧ k < 2^256 →
    last < generation d → d.frozen.Valid → d.frozen.policy.required = c →
    d.held.sections = w → d.held.version = 9 → ∀ i,
    History k (.pending last) (.live d [i]) ∧ Running d

theorem restartable {c : Contract} {w : Sections} (ok : matchesContract c w = true) :
    Restartable c w := by
  refine ⟨deployable ok,interruption,recover_after_issue,high_mono,still_retired,after_loss,exhausted,reader,?_⟩
  intro β k last d domain newer valid req same version i
  have gate : install d d.frozen.original.companion (some d.held) :=
    install_iff.mpr ⟨⟨valid,version,by rw [same,req]; exact ok⟩,rfl,rfl⟩
  exact next_owner domain newer gate i

end Functional.Wasm.Restart
