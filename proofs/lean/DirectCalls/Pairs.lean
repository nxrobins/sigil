import DirectCalls.Images

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Tool Byte)
open CodecWasm (Image binary candidate parse callee)
open Functional.Wasm (Bytes)

set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

def mix (t u : Tool) : Image := ⟨callee u,(candidate t).main⟩

theorem parsed (t u : Tool) :
    parse (binary (mix t u)) = some (mix t u) := by
  cases t <;> cases u <;> decide +kernel

theorem correct_pair (t u : Tool) :
    admissible t (mix t u) = true ↔ t.encoder = u.encoder := by
  cases t <;> cases u <;> decide +kernel

theorem fresh_pair (t u : Tool) :
    let raw := binary (mix t u)
    inspect t (provider u) raw (bind t (provider u) raw) = true ↔ t.encoder = u.encoder := by
  simp only [inspect,parsed,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,
    and_true,correct_pair]
  exact ⟨And.right,fun eq => ⟨compatible eq,eq⟩⟩

theorem distinct {t u : Tool} (ne : t ≠ u) :
    binary (mix t u) ≠ binary (candidate t) := by
  intro eq
  have h := parsed t u
  rw [eq,CodecWasm.round_trip] at h
  have same := congrArg Image.auxiliary (Option.some.inj h)
  cases t <;> cases u <;> first | contradiction | revert same; decide +kernel

theorem no_launch {t u : Tool} (ne : t ≠ u) (q xs b) :
    CodecWasm.launch t (binary (mix t u)) q xs b = none :=
  CodecWasm.nonmatching (distinct ne) q xs b

theorem checked_pair {t u : Tool} (same : t.encoder = u.encoder) :
    let raw := binary (mix t u)
    Relinked t (provider u) raw (bind t (provider u) raw) (mix t u) := by
  obtain ⟨m,yes⟩ := rechecked ((fresh_pair t u).mpr same)
  have eq := yes.decoded
  rw [parsed] at eq
  have hm : m = mix t u := (Option.some.inj eq).symm
  subst m
  exact yes

end DirectCalls
