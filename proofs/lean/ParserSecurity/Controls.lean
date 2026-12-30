import ParserSecurity.Claim

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Two complete executions include the final rejected attempt, if any.
-- Their instruction histories include all local and suspended frames.
theorem same_budget {o xs b m q ts t p q' ts' t' p'} (lim : xs.length ≤ 4096)
    (left : Run o xs b m q ts t p) (right : Run o xs b m q' ts' t' p') (a c : RAM) :
    q = q' ∧ ts = ts' ∧ t = t' ∧ p = p' ∧
    history xs a (attempts ts t p) = history xs c (attempts ts' t' p') ∧
    publish xs t p = publish xs t' p' := by
  obtain ⟨rfl,rfl,rfl⟩ := left.metered.unique right.metered
  obtain ⟨_,rfl,_⟩ := left.walk.same right.walk rfl
  exact ⟨rfl,rfl,rfl,rfl,(complete_observations lim left a c).2.2.2,rfl⟩

-- At a terminal denial no instruction is affordable, even if a
-- different continuation were proposed from the same live state.
theorem no_retry {o xs b m q ts s e} (run : Run o xs b m q ts s (some e))
    {signal dest} (step : Step o .aligned xs s signal dest) :
    signal = e ∧ ¬Prefix o xs b m (q ++ [signal]) (ts ++ [commit s signal dest]) dest := by
  obtain ⟨⟨_,blocked⟩,bad⟩ := run.metered.blocked
  obtain ⟨rfl,rfl⟩ := deterministic step blocked
  exact ⟨rfl,fun pre => bad ((extend_iff run.pre step).mp pre)⟩

-- Negative controls apply to the attempted instruction, before dispatch.
theorem forbidden_import {o xs b m q ts s t i args} (lim : xs.length ≤ 4096)
    (pre : Prefix o xs b m q ts s)
    (hit : next o xs (b-spent q) (m-held q) s = some t)
    (call : t.action = .call i args) (small : i < 8)
    (bad : ¬ ((i = 0 ∧ args = [1]) ∨ (i = 4 ∧ (args = [12] ∨ args = [1])))) : False := by
  rcases (enforce lim pre).edge with ⟨none,_⟩|⟨_,_,_,_,eq,h,_⟩
  · rw [none] at hit; contradiction
  obtain rfl := Option.some.inj (hit.symm.trans eq)
  apply bad
  rcases import_allowed h call small with ⟨rfl,rfl,_⟩|⟨n,rfl,rfl,width,_⟩
  · exact .inl ⟨rfl,rfl⟩
  · rcases width with rfl|rfl <;> simp

theorem forbidden_load {o xs t p width} (ok : Protected o xs t)
    (load : t.action = .load p width) (bad : p < 1024 ∨ cursor xs t.before.arena < p+width) :
    False := by
  obtain ⟨lo,hi,_⟩ := available ok load
  omega

theorem forbidden_store {o xs t p data} (ok : Protected o xs t)
    (write : t.action = .store p data)
    (bad : p ≠ cursor xs t.before.arena ∨ t.before.arena.bump < p + data.length) : False := by
  have allowed := (ok.2.2.2.2 (fun _ => 0)).1
  rw [write] at allowed
  simp only [Permit] at allowed
  omega

-- No equality claim at different Public inputs. The same answer may
-- have different control flow and instruction counts.
theorem distinct_control :
    requested [47,50] = requested [58,50] ∧
    (schedule .aligned [47,50]).length = 101 ∧ (schedule .aligned [58,50]).length = 109 ∧
    (paid .aligned [53,50] 0 37).length = 25 ∧
    (charged (observed (paid .aligned [53,50] 3 11))) = 3 ∧
    (reserved (observed (paid .aligned [53,50] 3 11))) = 0 ∧
    (reserved (observed (paid .aligned [53,50] 7 36))) = 36 := by decide +kernel

-- The index includes the eight imported functions. The pre-call check
-- and result proof must have selected the same logical entry.
theorem issuer_change {p s r} (ok : CompilationIdentity.check p s r = true)
    (t : CompilationIdentity.Snapshot)
    (change : r.inner ≠ t.inner ∨ r.entry ≠ t.entry ∨ r.csir ≠ t.csir) :
    CompilationIdentity.check p s t = false := by
  apply CompilationIdentity.stale ok
  rintro rfl
  simp at change

end ParserSecurity
