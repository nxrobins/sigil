import ExpressionTyped.Simulation

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- Paths are untrusted navigation hints for the certificate. A bit
-- selects one arm, and a jump consumes a step with no choice. Execution
-- always uses the actual condition. The proof checks both successors.
def descend (c : Cursor) (bit : Nat) : Cursor :=
  match (pending c).exit with
  | .jump d => d
  | .branch _ y n | .loop _ y n => if bit = 0 then n else y
  | _ => []

def site (p : Program) (path : List Nat) (live : List (Key × Nat)) (fs : Facts) : Point :=
  ⟨path.foldl descend [.code p.main],live.map (fun z => (z.1.slot,z.2)),fs⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def l0 : Layout :=
  [site p0 []
      [(.id_input_ptr,0),(.id_input_len,1)]
      [],
   site p0 [0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14)]
      [],
   site p0 [0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14)]
      [],
   site p0 [0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14)]
      [],
   site p0 [0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,13,0)],
   site p0 [0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,20,0)],
   site p0 [0,1,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,13,0)],
   site p0 [0,1,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,13,0)],
   site p0 [0,1,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,13,0)],
   site p0 [0,1,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_end,24)]
      [(.id_tag,13,0)],
   site p0 [0,1,1,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_end,24)]
      [(.id_tag,13,0)],
   site p0 [0,1,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_end,24)]
      [(.id_tag,13,0)],
   site p0 [0,1,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41)]
      [(.id_tag,4,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41)]
      [(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41)]
      [(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41)]
      [(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41)]
      [(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,13,3),(.id_tag,16,3),(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,13,4),(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,13,5),(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4),(.id_tag,20,5)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,13,6),(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4),(.id_tag,20,5)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4),(.id_tag,20,5),(.id_tag,20,6)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,13,7),(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4),(.id_tag,20,5),(.id_tag,20,6)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4),(.id_tag,20,5),(.id_tag,20,6),(.id_tag,20,7)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,13,8),(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4),(.id_tag,20,5),(.id_tag,20,6),(.id_tag,20,7)],
   site p0 [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_left,47),(.id_next,48)]
      [(.id_tag,16,3),(.id_tag,20,0),(.id_tag,20,3),(.id_tag,20,4),(.id_tag,20,5),(.id_tag,20,6),(.id_tag,20,7),(.id_tag,20,8)],
   site p0 [0,1,0,0,0,0,0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_dest,69)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,1,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_dest,69)]
      [(.id_tag,20,0)],
   site p0 [0,1,0,0,0,0,0,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_tag,16),(.id_right,33),(.id_top,34),(.id_value,41),(.id_dest,69)]
      [(.id_tag,20,0)],
   site p0 [0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14)]
      [],
   site p0 [0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14)]
      [],
   site p0 [0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80)]
      [],
   site p0 [0,0,1,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80)]
      [],
   site p0 [0,0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80)]
      [],
   site p0 [0,0,1,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86)]
      [(.id_answer,18,0)],
   site p0 [0,0,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86)]
      [(.id_answer,17,0)],
   site p0 [0,0,1,0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86)]
      [],
   site p0 [0,0,1,0,0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86),(.id_start,90)]
      [],
   site p0 [0,0,1,0,0,1,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86),(.id_start,90)]
      [],
   site p0 [0,0,1,0,0,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86),(.id_start,90)]
      [],
   site p0 [0,0,1,0,0,1,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86),(.id_start,90)]
      [(.id_answer,4,0)],
   site p0 [0,0,1,0,0,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86),(.id_start,90)]
      [(.id_answer,16,0)],
   site p0 [0,0,1,0,0,1,0,0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,7),(.id_stack,11),(.id_sp,13),(.id_i,14),(.id_answer,80),(.id_acc,86),(.id_start,90)]
      []]

theorem graph0 : validates p0 reader l0 = true := by decide +kernel

def l1 : Layout :=
  [site p1 []
      [(.id_input_ptr,0),(.id_input_len,1)]
      [],
   site p1 [0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15)]
      [],
   site p1 [0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15)]
      [],
   site p1 [0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15)]
      [],
   site p1 [0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_tag,13,0)],
   site p1 [0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_tag,20,0)],
   site p1 [0,1,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18),(.id_n,26),(.id_j,27)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18),(.id_n,26),(.id_j,27)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18),(.id_n,26),(.id_j,27)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18),(.id_n,26),(.id_j,27),(.id_end,39)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18),(.id_n,26),(.id_j,27),(.id_end,39)]
      [(.id_tag,13,0)],
   site p1 [0,1,1,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18),(.id_n,26),(.id_j,27),(.id_end,39)]
      [(.id_tag,13,0)],
   site p1 [0,1,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,13,0),(.id_tag,20,0)],
   site p1 [0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,20,0),(.id_tag,20,0)],
   site p1 [0,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,20,0),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,20,0),(.id_tag,4,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,20,0),(.id_tag,16,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,20,0),(.id_tag,4,3),(.id_tag,13,1),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,20,0),(.id_tag,4,3),(.id_tag,20,0),(.id_tag,20,1)],
   site p1 [0,1,0,0,0,1,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,20,0),(.id_tag,4,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,4,2),(.id_height,20,0),(.id_tag,16,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,16,2),(.id_height,20,0),(.id_tag,16,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,16,2),(.id_height,20,0),(.id_tag,16,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,16,2),(.id_height,20,0),(.id_tag,4,6),(.id_tag,16,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,16,2),(.id_height,20,0),(.id_tag,16,3),(.id_tag,16,6),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,16,2),(.id_height,20,0),(.id_tag,16,3),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,16,2),(.id_height,20,0),(.id_tag,16,3),(.id_tag,16,6),(.id_tag,18,8),(.id_tag,20,0)],
   site p1 [0,1,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15),(.id_tag,18)]
      [(.id_height,16,2),(.id_height,20,0),(.id_tag,16,3),(.id_tag,16,6),(.id_tag,17,8),(.id_tag,20,0)],
   site p1 [0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15)]
      [(.id_height,13,1)],
   site p1 [0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_buf,2),(.id_bad,9),(.id_i,13),(.id_height,14),(.id_pc,15)]
      [(.id_height,20,1)]]

theorem graph1 : validates p1 writer l1 = true := by decide +kernel

def layout : Guest → Layout | .interpreter => l0 | .compiler => l1

theorem graph (t : Guest) : validates (program t) (reference t) (layout t) = true := by
  cases t
  · exact graph0
  exact graph1

end ExpressionTyped
