import ExpressionTyped.DirectControl
import ExpressionTyped.Simulation

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Direct

theorem agrees (n : Word) (out : World) (k : Nat) : Agrees n out k := by
  induction k with
  | zero =>
    intro c env w r _
    simp [Completed,runFor,Returns]
  | succ k ih =>
    intro c env w r init
    let p := pending c
    change responds k p.exit n out (eval ⟨.live 0,r,w⟩ p.events) ↔ _
    rw [Returns]
    constructor
    · intro h
      obtain ⟨s,u,eq,res⟩ := live_result h
      unfold Script.events at eq
      obtain ⟨q,v,first,second⟩ := intermediate eq
      obtain ⟨f,seq,mid⟩ := read_sequence init first
      rw [←second] at res
      exact ⟨f,v,seq,(control_iff v ih mid p.exit).mp res⟩
    rintro ⟨f,v,seq,last⟩
    obtain ⟨q,first,mid⟩ := run_sequence init seq
    have endStep := (control_iff v ih mid p.exit).mpr last
    unfold Script.events eval
    rw [List.foldl_append]
    unfold eval at first
    rw [first]
    exact endStep

def initialEnv (xs : Array UInt8) : Env :=
  update (update (fun _ => none) .id_input_ptr (word base)) .id_input_len (word xs.size)

def resultAt (t : Guest) (xs : Array UInt8) (b k : Nat) (n : Word) (out : World) :=
  Returns n out k [.code (program t).main] (initialEnv xs) (.start xs b)

theorem direct (t : Guest) (xs : Array UInt8) (b k : Nat) (n : Word) (out : World) :
    resultAt t xs b k n out ↔
      (execute t xs b k).state.phase = .done n ∧ (execute t xs b k).state.world = out := by
  have init : named (initialEnv xs) (start (program t) xs b).state.regs := by
    intro x
    cases x <;> rfl
  exact (agrees n out k _ _ _ _ init).symm

theorem direct_air {t l} (h : Bridge t l) (xs : Array UInt8) (b k : Nat) (n : Word) (out : World) :
    resultAt t xs b k n out ↔
      (trace t xs b k).phase = .done n ∧ (trace t xs b k).world = out := by
  have eq := pairs (h.steps xs b k)
  rw [direct,eq.world,eq.phase]
  cases (trace t xs b k).phase <;> simp

end Direct

end ExpressionTyped
