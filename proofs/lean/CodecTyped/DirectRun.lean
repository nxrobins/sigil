import CodecTyped.DirectControl
import CodecTyped.Simulation

namespace Codec.Typed.Direct
open Air
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem agrees (t : Tool) (n : Nat) (out : Store) (k : Nat) : Agrees t n out k := by
  induction k with
  | zero =>
    intro c env w r _
    simp [Completed,runFor,Returns]
  | succ k ih =>
    intro c env w r init
    let p := pending c
    change responds t k p.exit n out (eval t ⟨.live 0,r,w⟩ p.events) ↔ _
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

def initialEnv (xs : Array Byte) : Env :=
  update (update (fun _ => none) .id_input_ptr 1024) .id_input_len xs.size

def resultAt (t : Tool) (xs : Array Byte) (b k n : Nat) (out : Store) :=
  Returns t n out k [.code (program t).main] (initialEnv xs) ⟨xs,none,b,[]⟩

theorem direct (t : Tool) (xs : Array Byte) (b k n : Nat) (out : Store) :
    resultAt t xs b k n out ↔
      (execute t xs b k).state.phase = .done n ∧ (execute t xs b k).state.world = out := by
  have init : named (initialEnv xs) (start (program t) xs b).state.regs := by
    intro x
    cases x <;> rfl
  exact (agrees t n out k _ _ _ _ init).symm

theorem direct_air {t l} (h : Bridge t l) (xs : Array Byte) (b k n : Nat) (out : Store) :
    resultAt t xs b k n out ↔
      (reached t xs b k).phase = .done n ∧ (reached t xs b k).world = out := by
  have eq := pairs (h.steps xs b k)
  rw [direct,eq.world,eq.phase]
  cases (reached t xs b k).phase <;> simp

end Codec.Typed.Direct
