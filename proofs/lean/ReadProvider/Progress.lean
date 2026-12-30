import ReadProvider.Contract

namespace ReadProvider
open CsvRead ReadRuntime
open ReadStartup (Subject Config)

variable {s : Subject} {c : Config} {f : Installation} {r : Request} {b : Nat}
  {a : Arena} {p : Path} {name : String} {trail : Trail} {h : IO.Handle}
  {plan : List IO.Progress}

def fixture (name : String) (p : Path) (h : IO.Handle) (plan : List IO.Progress) :=
  Evidence.resolved name (absolute p) (some (.held h (IO.schedule h plan ++ IO.eof h)))

/-- Construct an accepted run for every finite partition with retries.
    No successful host reply, delivered predicate or preinstalled input
    appears among the premises. -/
theorem progressing (pass : ReadStartup.accepts s = true) (roots : rootsOK r = true)
    (req : query c r b = some name) (valid : normal p = true)
    (hit : follow f.table f.root p = some trail) (grant : r.allows p = true)
    (frame : apart trail f.changes = true) (key : h.key = trail.key)
    (chunks : ∀ x ∈ plan, IO.Progress.good x) (data : f.source h.key = IO.bytes plan)
    (small : (IO.bytes plan).length ≤ fileLimit)
    (store : (allocate (pageState c r a) r.bump (IO.bytes plan).length).status = .written) :
    ∃ hist, assess s f c r a b (fixture name p h plan) = some (.guest (.ran hist
      ⟨if (IO.bytes plan).length < b then .result (packed r.bump (header (IO.bytes plan)).length)
        else .exhausted, min ((IO.bytes plan).length+1) b,
        (remember r.bump ((IO.bytes plan).take b)).reverse⟩
      (if (IO.bytes plan).length < b then .ok (header (IO.bytes plan)) else .fuel))) := by
  let obj : Object := ⟨p,h.key⟩
  let reply : Reply := ⟨some (name,obj),.complete obj (IO.bytes plan)⟩
  have full := IO.complete p h chunks
  have transferOK : transfer f p trail (.held h (IO.schedule h plan ++ IO.eof h)) =
      some (.complete obj (IO.bytes plan)) :=
    (held hit).mpr ⟨frame,key,by rw [data]; exact full⟩
  have seen : observe f c r b (fixture name p h plan) = some reply := by
    exact resolved.mpr ⟨req,p,trail,_,render valid,hit,granted.mpr ⟨grant,transferOK⟩,
      by simp [reply,obj,key]⟩
  have bytes : (IO.schedule h plan ++ IO.eof h).flatMap IO.payload = IO.bytes plan :=
    (IO.result full).2.resolve_right (by simp) |>.2
  have ok : CanDeliver f c r a b (fixture name p h plan) reply (IO.bytes plan) :=
    ⟨name,absolute p,h,_,obj,rfl,req,rfl,rfl,rfl,data.symm,bytes,small,store⟩
  exact ⟨_,service pass roots seen ok⟩

namespace Example
open CsvRead.Sample

def tree : Tree := fun slot =>
  if slot = (0,[97]) then some 1 else if slot = (1,[98]) then some 7 else none

def files : Installation := ⟨0,tree,[⟨(1,[99]),some 9⟩],fun _ => payload⟩
def handle : IO.Handle := ⟨42,7⟩
def parts : List IO.Progress :=
  [.chunk 64 [97,44],.retry 5,.chunk 8 [98,10,120,10]]

theorem good : ∀ x ∈ parts, IO.Progress.good x := by
  simp [parts,IO.Progress.good]

theorem possible (pass : ReadStartup.accepts s = true) :
    (∃ hist obs, assess s files {} request Cases.basic.arena 7 (fixture "a/b" obj.path handle parts) =
       some (.guest (.ran hist obs (.ok [97,44,98])))) ∧
    (∃ hist obs, assess s files {} request Cases.basic.arena 6 (fixture "a/b" obj.path handle parts) =
       some (.guest (.ran hist obs .fuel))) := by
  have both (n : Nat) (ask : query {} request n = some "a/b") :=
    @progressing s {} files request n Cases.basic.arena obj.path "a/b" ⟨7,[(0,[97]),(1,[98])]⟩ handle parts
      pass (by decide +kernel) ask (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl good rfl (by decide +kernel) (by decide +kernel)
  obtain ⟨_,yes⟩ := both 7 (by decide +kernel)
  obtain ⟨_,short⟩ := both 6 (by decide +kernel)
  exact ⟨⟨_,_,yes⟩,⟨_,_,short⟩⟩

end Example
end ReadProvider
