import HostEffects.Exact

namespace HostEffects.Examples
open CsvRead.Sample
open StreamLine.Examples

def sink : Sink :=
  ⟨FileWrite.Sample.sample.before,FileWrite.Sample.name,[],[FileWrite.Sample.root],
    FileWrite.Sample.file,FileWrite.Sample.old⟩

theorem ready : Ready sink FileWrite.Sample.target := by
  refine ⟨FileWrite.Sample.valid.1,rfl,⟨"out/data",by decide +kernel,rfl⟩,?_,rfl⟩
  exact ⟨FileWrite.Sample.root,by simp [sink],_,rfl⟩

def Demonstrates (b : Bundle) :=
  (∃ es, Comparison b request source memory 7 policy (fun _ => {}) 16 payload es ∧
    (StreamLine.view es).written = [97,44,98,10] ∧
    (∃ h obs, CsvRead.replay b.csv request source memory 7 =
      some (.ran h obs (.ok [97,44,98]))) ∧
    (∀ l engine, verify b l engine policy payload es [97,44,98,10] = true ∧
      verify b l engine policy payload es [97,44,98] = false)) ∧
  Written b sink FileWrite.Sample.target [97,44,98,10] [.quota 0,.failed] (-500) [97] ∧
  Written b sink FileWrite.Sample.target [97,44,98] [.quota 0,.interrupted] 0 [97,44,98]

theorem concrete {b} (ok : Valid b) : Demonstrates b := by
  have pos : Placed request memory 7 := ⟨placement,by decide,by decide⟩
  obtain ⟨es,joint⟩ := compare_runs ok request source memory 7 policy (fun _ => {}) 16
    payload pos stable delivered_bytes (by decide) (by decide) (by decide)
  refine ⟨⟨es,joint,joint.stream.written,?_,?_⟩,
    partial_write ok ready 97 44 [98,10] (by decide),
    write_all ok ready (by decide) (by simp [FileWrite.Progressing])⟩
  · obtain ⟨h,_,_,answer,_⟩ := joint.read
    exact ⟨h,_,answer⟩
  · intro l engine
    exact ⟨(verified.mpr ⟨ok,trace_iff.mp (required_trace joint.stream l engine)⟩),
      reject_stream _ _ _ _ _ _ _ (Or.inl (by decide))⟩

open StreamLine in
theorem late_commit {b} (ok : Valid b) (l engine) :
    let es := get ++ [Event.ask 2 send,.cancel,.delay 2,.commit 2 send [13],.delay 2,.reply 2 true]
    execute (b.line l) engine policy es = some (.stop .cancelled) ∧
    (view es).written = [13] ∧ verify b l engine policy [13,10,255] es [13] = false := by
  simp only [correspondence (ok.line l).2]
  exact ⟨late.1,late.2,reject_stream _ _ _ _ _ _ _ (Or.inl (by decide))⟩

open StreamLine in
theorem failed_reply {b} (ok : Valid b) (l engine) :
    let es := get ++ [Event.ask 2 send,.commit 2 send [13],.delay 2,.reply 2 false]
    execute (b.line l) engine policy es = some (.stop (.failed 2)) ∧
    (view es).written = [13] ∧ verify b l engine policy [13,10,255] es [13,10] = false := by
  simp only [correspondence (ok.line l).2]
  exact ⟨failed_after_partial.1,failed_after_partial.2,
    reject_stream _ _ _ _ _ _ _ (Or.inr (Or.inl (by decide)))⟩

open StreamLine in
theorem different_tail {b} (ok : Valid b) (l engine) :
    verify b l engine policy [13,10,255,1] full [13,10] = true ∧
    verify b l engine policy [13,10,254,1] full [13,10] = false := by
  refine ⟨?_,incompatible (by decide +kernel)⟩
  simp only [verify,valid.mpr ok,HostEffects.accepts,acceptsOutput,correspondence (ok.line l).2]
  decide +kernel

end HostEffects.Examples
