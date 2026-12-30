import StreamController.Source

namespace StreamController
open StreamLine StreamBudget

variable {i : Image} {p : Policy} {b : Nat} {e : Engine} {cs : List Pulse}
  {o : Observation} {source ys : Bytes} {pre : List Event}

theorem certified : certify i e p b source cs o = true ↔
    drive i e p b source cs = some o ∧ o.unused = [] := by
  simp only [certify,decide_eq_true_eq]

theorem checked_record (run : drive i e p b source cs = some o) :
    check i e p b o.record.report.log.events o.record = true :=
  Online.agrees.mp (observed run)

theorem effects (run : drive i e p b source cs = some o) :
    let es := o.record.report.log.events
    Faithful {rest := source} es ∧ Models source o.memory (view es) ∧
    es.length + o.unused.length = cs.length := by
  obtain ⟨h,_,rfl⟩ := driven run
  obtain ⟨phys,eq,len⟩ := controlled h e p (beginRun p,.active b) {rest := source} cs
  have same := transfer_log phys (first source)
  rw [eq] at same
  exact ⟨phys,same,len⟩

theorem earlier {m : Memory} {v : View} (good : Models source m v) :
    through v.received <+: through source := by
  rw [←good.1]
  by_cases hit : 10 ∈ v.received
  · rw [through_found hit];exact ⟨[],by simp⟩
  · rw [through_clear hit];exact (through_prefix _).trans (List.prefix_append ..)

theorem prefix_safe (run : drive i e p b source cs = some o)
    (part : pre <+: o.record.report.log.events) :
    let m := pre.foldl change {rest := source}
    SoundPrefix p pre ∧ Models source m (view pre) ∧
    (view pre).written <+: through source ∧
    requests pre ≤ 2*(view pre).written.length + 4 ∧
    requests pre ≤ 2*(through source).length + 4 ∧
    ∃ r, verify i e p b pre r = true ∧ r.log = ledger b pre := by
  have ok := (bound.mp (checked_record run)).2
  obtain ⟨safe,_,_,cut⟩ := any_cut ok part
  obtain ⟨_,_,_,s,trace,_⟩ := accepted.mp ok
  have fit := transfer_log (physical_prefix (effects run).1 part) (first source)
  have pref := safe.2.trans (earlier fit)
  have count := OutputBound.all trace part
  have lim := pref.length_le
  exact ⟨safe,fit,pref,count,by omega,cut⟩

theorem exactly (run : drive i e p b source cs = some o)
    (done : o.record.report.result = .normal (.stop .ok)) :
    let es := o.record.report.log.events
    Granted p ∧ o.memory.sink = through source ∧
    (10 ∉ o.memory.sink → o.memory.rest = []) ∧
    b = o.record.report.log.left + o.memory.sink.length + Tight.overhead es := by
  obtain ⟨_,⟨src,empty,writes⟩,_⟩ := effects run
  have ok : StreamBudget.accepts i e p b o.record.report.log.events o.record o.memory.sink = true := by
    simp only [StreamBudget.accepts,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨checked_record run,done,writes.symm⟩
  obtain ⟨_,_,grant,_,_,answer,eof,fee,_⟩ := reported ok
  refine ⟨grant,?_,fun miss => empty (eof miss),fee⟩
  rw [←src,answer]
  by_cases hit : 10 ∈ (view o.record.report.log.events).received
  · rw [through_found hit]
  · have clean : 10 ∉ o.memory.sink := by rw [answer,through_lf];exact hit
    rw [empty (eof clean),List.append_nil]

theorem sound (ok : answer i e p b source cs o = some ys) :
    Granted p ∧ ys = through source ∧
    ys = (view o.record.report.log.events).written ∧
    (10 ∉ ys → o.memory.rest = []) ∧
    b = o.record.report.log.left + ys.length + Tight.overhead o.record.report.log.events ∧
    o.unused = [] := by
  unfold answer at ok
  split at ok
  next good =>
    cases ok
    obtain ⟨run,used⟩ := certified.mp good.1
    obtain ⟨grant,out,empty,fee⟩ := exactly run good.2
    exact ⟨grant,out,(effects run).2.1.2.2.symm,empty,fee,used⟩
  contradiction

theorem denied (valid : checked i = true) (word : b < 2^64) (no : ¬ Granted p)
    (e source cs) :
    drive i e p b source cs = some
      ⟨⟨StreamBudget.bind i e p b,⟨⟨[],[],b,false⟩,.normal (.stop .denied)⟩⟩,{rest:=source},cs⟩ := by
  cases cs <;> simp [drive,valid,word,start,play,beginRun,no,act,guard,failure,
    result,finish,Run.log,Online.close]

end StreamController
