import WorkerRead.Prefix

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A trace over the parent's socket only. Outcomes include the final
    wait and clock, even when the bytes already form a complete message. -/
def Record.project (r : Record) (x : Exit) : Reads :=
  ⟨r.reads.map Read.attempt,r.lastCheck,r.eof,x⟩

def Snapshot.outcome (s : Snapshot) (x : Exit) : Outcome :=
  match s.reason with
  | .eof => complete s.buf x.polls x.finish
  | .timeout => .deadline
  | _ => .failed

def plain (s : Snapshot) : Outcome :=
  match s.reason with
  | .eof => .received s.buf
  | .timeout => .deadline
  | _ => .failed

theorem refines (b : Bytes) (c : Counts) (rs : List Read) (r : Reads) :
    (stop (scan ⟨b,c,.waiting⟩ rs) r.lastCheck r.eof).outcome r.child =
      drain b r (rs.map Read.attempt) := by
  induction rs generalizing b c with
  | nil =>
    cases z : r.eof <;> by_cases h : wall ≤ r.lastCheck <;>
      simp [drain,scan,stop,Snapshot.outcome,z,h]
  | cons a rest ih =>
    simp only [scan,List.map_cons,drain,step,ne_eq,not_true_eq_false,if_false,Read.attempt]
    split_ifs with late big
    · rw [frozen (by simp)]
      rfl
    · rw [frozen (by simp)]
      rfl
    · exact ih _ _

theorem projection (r : Record) (x : Exit) :
    r.snapshot.outcome x = drain [] (r.project x) (r.project x).parts :=
  refines [] {} r.reads (r.project x)

theorem process_projection (os : Platform) (f : Flight) (r : Record) :
    (conclude os f (plain r.snapshot)).outcome = r.snapshot.outcome (status os f.wait) := by
  cases h : r.snapshot.reason <;>
    simp only [plain,h,Snapshot.outcome,conclude,abandon]
  exact erased ..

theorem no_poll (os : Platform) (f : Flight) (s : Snapshot) (h : s.reason ≠ .eof) :
    conclude os f (plain s) = ⟨plain s,[],dropped os f.primary,false⟩ := by
  cases eq : s.reason <;> simp_all [plain,conclude,abandon]

theorem closed_iff (os : Platform) (f : Flight) (r : Record) (wire : Bytes) :
    (conclude os f (plain r.snapshot)).outcome = .received wire ↔
    Passing r.reads ∧ r.lastCheck < wall ∧ r.eof = true ∧ wire = bytesOf r.reads ∧
      Reaped os f.wait := by
  have h := has_bytes r wire
  rw [process_projection]
  unfold Snapshot.outcome
  have hc := complete_iff r.snapshot.buf wire (status os f.wait).polls (status os f.wait).finish
  change _ ↔ Clean (status os f.wait) ∧ _ at hc
  rw [clean_iff] at hc
  cases eq : r.snapshot.reason <;> grind

theorem exact_count {os : Platform} {f : Flight} {r : Record} {wire : Bytes}
    (ok : (conclude os f (plain r.snapshot)).outcome = .received wire) :
    r.snapshot = ⟨wire,tally {} r.reads,.eof⟩ ∧
      (r.snapshot.counts.total = r.reads.length) ∧
      ∀ ys, ys <+: r.reads → (scan {} ys).reason = .waiting ∧
        (scan {} ys).buf <+: wire ∧ (scan {} ys).counts.total = ys.length := by
  obtain ⟨valid,early,eof,rfl,_⟩ := (closed_iff ..).mp ok
  have eq : r.snapshot = ⟨bytesOf r.reads,tally {} r.reads,.eof⟩ := by
    simp [Record.snapshot,progress valid,stop,Nat.not_le.mpr early,eof]
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    simp only [total_tally]; exact Nat.zero_add _
  · intro ys pref
    obtain ⟨pass,pre⟩ := passing_prefix valid pref
    rw [progress pass]
    exact ⟨rfl,pre,by simp only [total_tally]; exact Nat.zero_add _⟩

end WorkerRead
