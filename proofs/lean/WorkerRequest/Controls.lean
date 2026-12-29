import WorkerRequest.Claim

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem parent_snapshot (d : Endpoint) (s : Session) :
    (parent d s).fresh = some d.held := rfl

theorem history_rejected {d : Endpoint} {c : Call} {s : Session}
    (failed : handle s.worker (inputFrame d c s) = none) :
    (history d c s).fresh = none := by
  simp [history,failed]

theorem history_success {d : Endpoint} {c : Call} {s : Session} {out : Receipt}
    (ok : handle s.worker (inputFrame d c s) = some out) :
    (history d c s).fresh =
      some ⟨out.packet.record,out.capture.record.sections,9,out.packet.cert⟩ := by
  simp [history,ok,snapshot_exact ok]

theorem exact_fields (b : Build) (r : Bytes) :
    seals b r = (b.hash r).val ++ b.compiler.val ++ b.runtime.val ++ b.proof.val ++ b.kernel.val := rfl

theorem operations :
    code .install = 0 ∧ code (.call 0 []) = 1 ∧
    operation ⟨.firstLine,1,4,5⟩ 1 [0,0,0,0,0,0,0,2,0,0,0,2,10,0] = none ∧
    operation ⟨.firstLine,1,4,5⟩ 1 [0,0,0,0,0,0,0,3,0,0,0,2,10,0] = some (.call 3 [10,0]) ∧
    operation ⟨.echo,1,4,5⟩ 1 [0,0,0,0,0,0,0,0,0,0,0,0] = some (.call 0 []) ∧
    operation ⟨.echo,1,4,5⟩ 0 [0] = none ∧
    operation ⟨.echo,1,4,5⟩ 2 [] = none := by decide +kernel

theorem lengths :
    readSection 9 [9,2,0,0,0,0,255,10] = some ([0,255],[10]) ∧
    readSection 9 [9,0,0,0,2,0,255,10] = none ∧
    bounded 1024 [0,0,0,2,0,255,10] = some ([0,255],[10]) ∧
    bounded 1024 [2,0,0,0,0,255,10] = none := by decide +kernel

theorem wrong_stable {j : Job} {xs : Bytes} {x : Packet} {f : Capture}
    (bad : f.stable ≠ some x.cert) : prepareChild j xs ≠ some (x,f) :=
  fun ok => bad ((prepares ..).mp ok).certificate

theorem failed_capture {w : Worker} {xs : Bytes} {x : Packet} (got : parse xs = some x)
    (failed : w.job.compile x.frozen.name x.frozen.text = none) :
    handle w xs = none := by
  apply no_response
  simp [prepareChild,got,failed]
end WorkerRequest
