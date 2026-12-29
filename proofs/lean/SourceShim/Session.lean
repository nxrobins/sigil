import SourceShim.Cuts
import SourceShim.Fill

namespace SourceShim
open HostSources
open KeyValue (Input)

/-- Reselect the live grant at every request, keeping the per-execution
    state after every attempted delivery. -/
def continueWith (g : Grants) (x : Generator × Input) :
    List Request → Generator × Input
  | [] => x
  | (a,s) :: more =>
      let mode := resolve (cached x.1) (g.random.any Option.isNone)
      let d := predict mode x.2 s a
      continueWith g (d.next,d.after) more

theorem resume_append (k i before rest) :
    resume k i (before ++ rest) =
    resume (resume k i before).1 (resume k i before).2 rest := by
  induction before generalizing k i with
  | nil => rfl
  | cons p xs ih => cases p; exact ih _ _

theorem continues (g : Grants) (i history more) :
    continueWith g (resume (selected g.random) i history) more =
    resume (selected g.random) i (history ++ more) := by
  induction more generalizing history with
  | nil => simp [continueWith]
  | cons p ps ih =>
    rcases p with ⟨a,s⟩
    have step := ih (history ++ [(a,s)])
    rw [List.append_assoc,List.singleton_append,resume_append _ _ history [(a,s)]] at step
    simp only [continueWith,at_use]
    rw [(Plan.full (meaning ..)).2.2.1,(Plan.full (meaning ..)).2.2.2]
    exact step

def start (g : Grants) (i : Input) (history : List Request) :=
  continueWith g (selected g.random,i) history

theorem history_eq (g i history) : start g i history = resume (choose g.random) i history := by
  have p := continues g i [] history
  simpa [start,resume,precedence] using p

def mode (g : Grants) (i : Input) (history : List Request) :=
  resolve (cached (start g i history).1) (g.random.any Option.isNone)

theorem current (g i history) : mode g i history = (start g i history).1 := by
  rw [mode,history_eq,←precedence]
  exact at_use g i history

def plan (g : Grants) (i : Input) (history : List Request) (a : Int32) (s : Service) :=
  predict (mode g i history) (start g i history).2 s a

theorem after_history (g i history a s) :
    let x := resume (choose g.random) i history
    Summary (plan g i history a s) (draw x.1 x.2 s a) := by
  rw [plan,current,history_eq]
  exact meaning ..

theorem safe_cut {g i history a s vs} (ok : valid g = true)
    (sub : vs <+: (plan g i history a s).path) :
    let x := start g i history
    let d := plan g i history a s
    Permitted x.1 x.2 s a (d.log vs) ∧ Authorized g a (d.log vs) ∧
      (x.1 = .denied ∨ ¬Allowed a → d.after = x.2 ∧ d.next = x.1 ∧
       ∀ e ∈ d.log vs, (∃ b, e = .enter b) ∨ (∃ z, e = .reply z)) := by
  have law := after_history g i history a s
  have cut := draw_cut law sub
  have permit := every_cut cut
  rw [history_eq]
  exact ⟨permit,session_cut ok _ _ _ _ _ cut,fun no => by
    rw [(Plan.full law).2.2.1,(Plan.full law).2.2.2]
    exact no_provider permit no⟩

theorem fixed_debit {g : Grants} {x} (seed : first g.random = some x)
    {a} (allowed : Allowed a) (i s) :
    let d := plan g i [] a s
    d.next = .fixed (advance (count a.toInt.toNat) x) ∧
    .words (count a.toInt.toNat) ∈ d.log d.path ∧
    1 + Fill.work (count a.toInt.toNat) a.toInt.toNat = 3 + 13 * count a.toInt.toNat + 7*a.toInt.toNat := by
  have picked : choose g.random = .fixed x := by rw [←precedence,selected,seed]; rfl
  have proof := Plan.full (after_history g i [] a s)
  simp only [resume,picked,fixed allowed] at proof
  dsimp only
  rw [proof.2.2.1,proof.1]
  exact ⟨deliver_next ..,by simp [record],(Fill.full x _).2.2⟩

end SourceShim
