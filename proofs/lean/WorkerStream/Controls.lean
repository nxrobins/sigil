import WorkerStream.Claim

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Prefix safety applies even if the rest of the writes, a final
    flush, a later read, cleanup, or all subsequent progress fails. -/
theorem prefix_safe {m input actions q}
    (h : play m {source := input} actions = .ok q) :
    buffer q ++ q.pending ++ q.source = input ∧
      (buffer q).length ≤ limit m ∧ (q.closed = true → q.source = []) ∧
      (m = .response → ∀ part ∈ q.parts, part.elapsed < wall) := by
  have start : content {source := input} = input := by simp [content,buffer,collect]
  obtain ⟨⟨closed,size,time⟩,same⟩ := invariant h (start_sound ..) start
  exact ⟨by rw [List.append_assoc]; exact same,size,closed,time⟩

theorem wrong_result {p : Program} {u d z c e g r host}
    (bound : Bound d r host) {a}
    (invoked : p.invoke (captured d r) c.input.toList c.budget [] = some a)
    (bad : a.val ≠ expectedReply d.frozen c) :
    ∃ reason, (decideCall d c g e (parent d (session d c p z u))).decision = .refused reason := by
  cases eq : (decideCall d c g e (parent d (session d c p z u))).decision with
  | refused why => exact ⟨_,rfl⟩
  | returned v =>
    obtain ⟨_,_,_,_,correct,_,⟨_,b,run,rfl⟩,_⟩ := (criteria bound ..).mp eq
    exact False.elim (bad ((congrArg Subtype.val (Option.some.inj (invoked.symm.trans run))).trans
      correct))

theorem unchecked {p : Program} {u : Run} {z c e g d r host}
    (bound : Bound d r host)
    (failed : ¬Checked p.pin p.hashImage u.image ∨ ¬Installed p.os u.setup ∨
      ¬Reaped p.os u.exit ∨ u.request.eof = false ∨ u.response.eof = false) :
    ∃ reason, (decideCall d c g e (parent d (session d c p z u))).decision = .refused reason := by
  apply withheld _ bound
  rintro ⟨⟨img,setup,⟨_,req,_,_⟩,⟨_,res,_,_⟩,clean⟩,_⟩
  grind

theorem clocks :
    wall = 10000000000 ∧ limit .response = 4148 ∧ limit .request = 4330754 ∧
    attempt .request {source := [0]} (.retryWrite wall) = .deadline ∧
    attempt .response {source := [0]} (.read 1 wall) = .deadline ∧
    channel .response [] ⟨[.closeWrite],wall,true⟩ = .deadline ∧
    scan 0 0 wall [] = .deadline ∧ scan 1 0 0 [⟨wall,[0]⟩] = .deadline := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ordering (m : Mode) :
    attempt m {source := [0]} (.write 0 0) = .failed ∧
    attempt m {source := [0]} (.read 1 0) = .failed ∧
    attempt m {source := [0]} .closeWrite = .failed ∧
    channel m [0] ⟨[.write 1 0,.closeWrite],0,true⟩ = .failed ∧
    channel m [0] ⟨[.write 1 0,.read 1 0],0,true⟩ = .failed ∧
    channel m [0] ⟨[.write 1 0,.closeWrite,.read 1 0],0,false⟩ = .failed ∧
    channel m [] ⟨[.closeWrite,.closeWrite],0,true⟩ = .failed ∧
    channel m [] ⟨[.fault],0,true⟩ = .failed := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fragments (m : Mode) :
    channel m [1,2,3] ⟨[.retryWrite 0,.write 2 1,.read 1 2,.retryRead 3,.write 1 4,
      .closeWrite,.read 2 5],6,true⟩ = .ok [⟨2,[1]⟩,⟨3,[]⟩,⟨5,[2,3]⟩] := by
  cases m <;> rfl

theorem signed_fields (t : Approval.Context) (p : Program) :
    (context t p).target = target p.os ∧ (context t p).worker = p.pin ∧
    (context t p).domain = t.domain ∧ (context t p).key = t.key ∧
    (context t p).report = t.report ∧ (context t p).provider = t.provider ∧
    (context t p).name = t.name ∧ (context t p).source = t.source ∧
    (context t p).certificate = t.certificate :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem platform_checks :
    target .darwin = 1 ∧ target .linux = 2 ∧
    caps .linux = [(.core,0),(.file,0),(.cpu,8),(.descriptors,64),(.address,17179869184)] ∧
    caps .darwin = [(.core,0),(.file,0),(.cpu,8),(.descriptors,64)] ∧
    groupOK .darwin {immediate with group := .permission} = true ∧
    groupOK .darwin {immediate with group := .permission,finishExit := false} = false ∧
    groupOK .linux {immediate with group := .permission} = false ∧
    clamp ⟨none,none⟩ 64 = 64 ∧ clamp ⟨some 2,some 3⟩ 8 = 2 ∧
    clamp ⟨none,some 4⟩ 8 = 4 := by decide +kernel
end WorkerStream
