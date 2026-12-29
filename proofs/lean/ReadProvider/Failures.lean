import ReadProvider.Relocate

namespace ReadProvider.Failures
open CsvRead ReadRuntime
open ReadStartup (Subject Config)

variable {s : Subject} {c : Config} {f : Installation} {r : Request} {b : Nat}
  {name : String} {wire : Bytes} {v : Reply} {h : IO.Handle}
  {es : List IO.Record} {o : Object} {xs : Bytes}

/-- Localize observable differences between canonicalization failure,
    refusal of an identified path and failure of an authorized transfer.
    Each error reaches the guest before its first cooperative charge. -/
theorem missing (pass : ReadStartup.accepts s = true) (roots : rootsOK r = true)
    (req : query c r b = some name) (f a) :
    assess s f c r a b (.missing name) = some (.guest (.ran
      (CsvRead.finish [.call r.input,.canonicalize name,.resolved none] (.error .unresolved))
      ⟨.result (-404),0,[]⟩ (.hostError 404))) := by
  obtain ⟨cat,le,ready,bound,text⟩ := asked.mp req
  have seen : observe f c r b (.missing name) = some absent := by simp [observe,req]
  rw [agreement pass roots cat le ready seen]
  rw [CsvRead.missing cat bound text (by rfl)]
  rfl

theorem denied (pass : ReadStartup.accepts s = true) (roots : rootsOK r = true)
    (seen : observe f c r b (.resolved name wire none) = some v) (a) :
    ∃ obj, v.target = some (name,obj) ∧
      assess s f c r a b (.resolved name wire none) = some (.guest (.ran
        (CsvRead.finish (prelude r name obj false) (.error .forbidden))
        ⟨.result (-403),0,[]⟩ (.hostError 403))) := by
  rw [agreement pass roots (asked.mp (resolved.mp seen).1).1
    (asked.mp (resolved.mp seen).1).2.1 (asked.mp (resolved.mp seen).1).2.2.1 seen]
  obtain ⟨req,p,trail,t,_,_,act,rfl⟩ := resolved.mp seen
  obtain ⟨cat,_,_,bound,text⟩ := asked.mp req
  refine ⟨⟨p,trail.key⟩,rfl,?_⟩
  rw [CsvRead.denied cat bound text (o:=⟨p,trail.key⟩) (lookup.mpr rfl)
    (ReadProvider.denied.mp act).1]
  rfl

theorem unopened (pass : ReadStartup.accepts s = true) (roots : rootsOK r = true)
    (seen : observe f c r b (.resolved name wire (some .failed)) = some v) (a) :
    ∃ obj, v.target = some (name,obj) ∧
      assess s f c r a b (.resolved name wire (some .failed)) = some (.guest (.ran
        (CsvRead.finish (answer r name obj .unopened) (.error .io))
        ⟨.result (-404),0,[]⟩ (.hostError 404))) := by
  obtain ⟨obj,ok,req,_⟩ := authorized seen (pageState c r a)
  obtain ⟨_,_,_,eq,askedFor,_,_,_,_,tx,target⟩ := req
  cases eq
  obtain ⟨cat,le,ready,_⟩ := asked.mp askedFor
  refine ⟨obj,target,?_⟩
  rw [agreement pass roots cat le ready seen]
  have failed : ((v.host (pageState c r a)).world r).fetch obj.path = .unopened := by
    rw [requested target]
    exact (Option.some.inj tx).symm
  rw [host_error .csv _ _ (exact_history.mpr ⟨cat,.reading ok (.unopened failed)⟩)
    (e:=.io) rfl]
  rfl

theorem partial_read (pass : ReadStartup.accepts s = true) (roots : rootsOK r = true)
    (seen : observe f c r b (.resolved name wire (some (.held h es))) = some v)
    (stop : v.tx = .interrupted o xs) (a) :
    xs = es.flatMap IO.payload ∧ xs <+: f.source o.key ∧
    assess s f c r a b (.resolved name wire (some (.held h es))) = some (.guest (.ran
      (CsvRead.finish (answer r name o (.interrupted o xs)) (.error .io))
      ⟨.result (-404),0,[]⟩ (.hostError 404))) := by
  obtain ⟨bytes,sub,_⟩ := ReadProvider.interrupted seen stop a
  obtain ⟨x,ok,req,_⟩ := authorized seen (pageState c r a)
  obtain ⟨_,_,_,_,askedFor,_,_,_,_,_,target⟩ := req
  obtain ⟨cat,le,ready,_⟩ := asked.mp askedFor
  have same : x = o :=
    stable seen _ name x o ok.decoded ok.resolved ((allows_iff ..).mpr ok.root)
      (by rw [requested target,stop]; rfl) |>.symm
  subst x
  refine ⟨bytes,sub,?_⟩
  rw [agreement pass roots cat le ready seen]
  rw [CsvRead.interrupted cat ok ((requested target).trans stop)]
  rfl

end ReadProvider.Failures
