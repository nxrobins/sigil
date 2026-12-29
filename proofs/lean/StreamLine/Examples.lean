import StreamLine.Controller

namespace StreamLine.Examples
open Event

def policy : Policy := ⟨7,11,some 7,some 11,4⟩
def boot := turn {} 0 (.start 7 11) []
def get := boot ++ turn ⟨0,1,2⟩ 1 (.read 7 4) [13,10,255]
def send := Op.write 11 [13,10]
def first := get ++ turn {} 2 send [13]
def closed := turn {} 4 (.close 7) [] ++ turn {} 5 (.close 11) []
def full := first ++ turn {} 3 (.write 11 [10]) [10] ++ closed

theorem pending : replay policy (get ++ [ask 2 send]) =
    some (.pending 2 (.write [13,10] true) false) := by decide +kernel

theorem success : replay policy full = some (.stop .ok) ∧
    (view full).written = [13,10] ∧ (view full).received = [13,10,255] := by decide +kernel

theorem split_write : replay policy first = some (.ready 3 (.write [10] true)) := by decide +kernel

theorem omit_lf : replay policy (get ++ [ask 2 (.write 11 [13])]) = none := by decide +kernel

theorem truncate : replay policy (first ++ [ask 3 (.close 7)]) = none := by decide +kernel

theorem short : replay policy (boot ++ turn {} 1 (.read 7 4) [65] ++
    turn {} 2 (.write 11 [65]) [65] ++ [ask 3 (.close 7)]) = none := by decide +kernel

theorem eof : replay policy (boot ++ turn {} 1 (.read 7 4) [65] ++
    turn {} 2 (.write 11 [65]) [65] ++ turn {} 3 (.read 7 4) [] ++ closed) =
    some (.stop .ok) := by decide +kernel

theorem failed_after_partial :
    let es := get ++ [ask 2 send,commit 2 send [13],delay 2,reply 2 false]
    replay policy es = some (.stop (.failed 2)) ∧ (view es).written = [13] := by decide +kernel

theorem late :
    let es := get ++ [ask 2 send,cancel,delay 2,commit 2 send [13],delay 2,reply 2 true]
    replay policy es = some (.stop .cancelled) ∧ (view es).written = [13] := by decide +kernel

theorem cancel_no_restart :
    replay policy (get ++ [ask 2 send,cancel,ask 3 (.read 7 4)]) = none := by decide +kernel

theorem wrong_ticket : replay policy (first ++ [reply 2 true]) = none := by decide +kernel

theorem wrong_grant : replay {policy with readGrant := some 11} boot = none := by decide +kernel

theorem same_identity : replay {policy with output := 7, writeGrant := some 7} [] =
    some (.stop .denied) := by decide +kernel

theorem zero_capacity : replay {policy with capacity := 0} [] =
    some (.stop .denied) := by decide +kernel

theorem wrong_commit : replay policy (get ++ [ask 2 send,commit 2 send [10]]) =
    none := by decide +kernel

theorem wrong_session : replay policy (get ++ [ask 2 (.write 7 [13,10])]) =
    none := by decide +kernel

theorem zero_write : replay policy (get ++ [ask 2 send,commit 2 send []]) =
    none := by decide +kernel

theorem hidden_reply : replay policy (get ++ [ask 2 send,reply 2 true]) =
    none := by decide +kernel

theorem no_request : replay policy (get ++ [commit 2 send [13]]) = none := by decide +kernel

theorem tail_after_close : replay policy (full ++ [ask 6 (.read 7 4)]) = none := by decide +kernel

theorem altered_output (i engine) : acceptsOutput i engine policy full [13] = false :=
  false_output (by decide +kernel)

theorem one_short : replay policy (session policy (fun _ => {}) 7 [65,66]) =
    some (.ready 7 .closeOut) := by decide +kernel

theorem tight : replay policy (session policy (fun _ => {}) 8 [65,66]) =
    some (.stop .ok) := by decide +kernel

end StreamLine.Examples
