import SourceShim.Inspect

namespace SourceShim
open HostSources

def Within (clock : Bool) (vs : List Visit) :=
  ∀ u ∈ (tags vs).flatMap uses, u ∈ access clock

def SafeDraw (i : Invocation) (past : List Request) (n : Int32) (s : Service) (j : List Action) :=
  let y := start i.grants i.initial past
  Permitted y.1 y.2 s n j ∧ Authorized i.grants n j

def Safe (i : Invocation) (x : Record) :=
  match x.port with
  | .clock => x.draws = [] ∧ x.time <+: (clock i.grants i.wall).log ∧
      (Tick.request ∈ x.time → i.grants.time ≠ [] ∧ ∀ v ∈ i.grants.time, v = none)
  | .discarded => x.time = [] ∧ SafeDraw i [] 1 i.firstCall x.draws
  | .finalDraw => x.time = [] ∧ ∃ left right, x.draws = left ++ right ∧
      (if i.tool = Tool.next then
        left = i.discard.complete.log ∧ SafeDraw i [] 1 i.firstCall left
        else left = []) ∧ SafeDraw i i.history i.arg i.lastCall right

theorem safe_draw {i : Invocation} (ok : valid i.grants = true) {past a s vs}
    (part : vs <+: (plan i.grants i.initial past a s).path) :
    Within false vs ∧ SafeDraw i past a s ((plan i.grants i.initial past a s).log vs) := by
  have legal := safe_cut ok part
  have p := footprint part
  rw [(after_history ..).1] at p
  exact ⟨p,legal.1,legal.2.1⟩

theorem authorized {i : Invocation} (ok : valid i.grants = true) (h) {p vs}
    (part : vs <+: path i p) :
    Safe i (report i h p vs) ∧ Within (p == .clock) vs ∧ Within false (report i h p vs).prior := by
  have empty : Within false [] := by simp [Within,tags]
  cases p with
  | clock =>
    have sub := (time_prefix part).1
    have uses := footprint part
    rw [(time_meaning ..).1] at uses
    exact ⟨⟨rfl,sub,(clock_cut sub).1⟩,uses,empty⟩
  | discarded =>
    have law := safe_draw ok part
    exact ⟨⟨rfl,law.2⟩,law.1,empty⟩
  | finalDraw =>
    have law := safe_draw ok part
    have first := safe_draw (i:=i) (past:=[]) (a:=1) (s:=i.firstCall) ok (List.prefix_refl _)
    have log : i.discard.log i.discard.path = i.discard.complete.log := by
      simp [Plan.log,Plan.path,(executes _).2,Plan.complete,interpret]
    by_cases next : i.tool = .next
    · simp only [report,next,if_true,Safe]
      exact ⟨⟨trivial,_,_,rfl,⟨log,first.2⟩,law.2⟩,law.1,first.1⟩
    · simp only [report,if_neg next,Safe]
      exact ⟨⟨trivial,_,_,rfl,rfl,law.2⟩,law.1,empty⟩

theorem safety {b i h x} (ok : inspect b i h x = true) :
    i.run b = some i.expected ∧ Safe i x ∧ Within (x.port == .clock) x.seen ∧
    Within false x.prior ∧ (x.reply.isSome = true ↔ x.seen = path i x.port) := by
  obtain ⟨pkg,rdy,_,part,eq⟩ := acceptance.mp ok
  have law := authorized (ready rdy).1 h part
  exact ⟨settled (exact_package.mpr pkg) rdy,eq.symm ▸ law.1,law.2.1,
    by rw [congrArg Record.prior eq]; exact law.2.2,complete_iff ok⟩

end SourceShim
