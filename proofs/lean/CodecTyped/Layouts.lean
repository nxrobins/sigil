import CodecTyped.Simulation

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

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
   site p0 [1]
      [(.id_input_ptr,0),(.id_triples,2),(.id_rem,4),(.id_out_len,7)]
      [],
   site p0 [0]
      [(.id_input_ptr,0),(.id_triples,2),(.id_rem,4),(.id_out_len,7)]
      [],
   site p0 [1,0]
      [(.id_input_ptr,0),(.id_triples,2),(.id_rem,4),(.id_out_len,7)]
      [],
   site p0 [1,0,0]
      [(.id_input_ptr,0),(.id_rem,4),(.id_out_len,7),(.id_out_ptr,12),(.id_in_i,13),(.id_out_i,14),(.id_full_end,15)]
      [],
   site p0 [1,0,0,1]
      [(.id_input_ptr,0),(.id_rem,4),(.id_out_len,7),(.id_out_ptr,12),(.id_in_i,13),(.id_out_i,14),(.id_full_end,15)]
      [],
   site p0 [1,0,0,0]
      [(.id_input_ptr,0),(.id_rem,4),(.id_out_len,7),(.id_out_ptr,12),(.id_in_i,13),(.id_out_i,14)]
      [],
   site p0 [1,0,0,0,1]
      [(.id_input_ptr,0),(.id_out_len,7),(.id_out_ptr,12),(.id_in_i,13),(.id_out_i,14)]
      [],
   site p0 [1,0,0,0,0]
      [(.id_input_ptr,0),(.id_rem,4),(.id_out_len,7),(.id_out_ptr,12),(.id_in_i,13),(.id_out_i,14)]
      [(.id_rem,20,1)],
   site p0 [1,0,0,0,1,0]
      [(.id_out_len,7),(.id_out_ptr,12)]
      [],
   site p0 [1,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_out_len,7),(.id_out_ptr,12),(.id_in_i,13),(.id_out_i,14)]
      [],
   site p0 [1,0,0,0,0,0]
      [(.id_out_len,7),(.id_out_ptr,12)]
      []]

theorem graph0 : validates p0 (entry0).meter l0 = true := by decide +kernel

def l1 : Layout :=
  [site p1 []
      [(.id_input_ptr,0),(.id_input_len,1)]
      [],
   site p1 [0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_i,9),(.id_j,10),(.id_carry,11),(.id_divisor,12)]
      [],
   site p1 [0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_i,9),(.id_j,10),(.id_carry,11),(.id_divisor,12)]
      [],
   site p1 [0,0]
      [(.id_out,2),(.id_j,10),(.id_carry,11),(.id_divisor,12)]
      [],
   site p1 [0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_i,9),(.id_j,10),(.id_carry,11),(.id_divisor,12),(.id_residue,17)]
      [(.id_divisor,13,64)],
   site p1 [0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_i,9),(.id_j,10),(.id_carry,11),(.id_divisor,12),(.id_residue,17)]
      [(.id_divisor,20,64)],
   site p1 [0,1,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_i,9),(.id_j,10),(.id_carry,11),(.id_divisor,12)]
      [],
   site p1 [0,0,1]
      [(.id_out,2),(.id_j,10),(.id_carry,11),(.id_divisor,12)]
      [(.id_divisor,18,4)],
   site p1 [0,0,0]
      [(.id_out,2),(.id_j,10)]
      [],
   site p1 [0,0,0,0]
      [(.id_out,2),(.id_j,10)]
      [],
   site p1 [0,0,1,1]
      [(.id_out,2),(.id_j,10)]
      [],
   site p1 [0,0,1,0]
      [(.id_out,2),(.id_j,10)]
      []]

theorem graph1 : validates p1 (entry1).meter l1 = true := by decide +kernel

def l2 : Layout :=
  [site p2 []
      [(.id_input_ptr,0),(.id_input_len,1)]
      [],
   site p2 [1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11)]
      [],
   site p2 [0]
      [(.id_err,11)]
      [],
   site p2 [1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11)]
      [],
   site p2 [1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19)]
      [],
   site p2 [1,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19)]
      [],
   site p2 [1,0,0,0]
      [(.id_out,4),(.id_j,19)]
      [],
   site p2 [1,0,0,1,1]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_c,29),(.id_d,33)]
      [],
   site p2 [1,0,0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_c,29),(.id_d,33)]
      [],
   site p2 [1,0,0,1,0,0,1]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_c,29),(.id_d,33)]
      [],
   site p2 [1,0,0,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_c,29),(.id_d,33)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_d,33),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_c,29),(.id_d,33),(.id_used,41),(.id_x,42),(.id_y,43)]
      [(.id_c,20,61)],
   site p2 [1,0,0,1,0,0,0,0,1,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,0]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0,0,0,0,0,1]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_d,33),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_d,33),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_d,33),(.id_used,41),(.id_x,42),(.id_y,43)]
      [(.id_d,20,61)],
   site p2 [1,0,0,1,0,0,0,0,0,0,0,0,1]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,1,1]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_a,21),(.id_b,24),(.id_used,41),(.id_x,42),(.id_y,43)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [(.id_used,20,1)],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,0]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,0,1,0]
      [(.id_err,11)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_first,68),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,1,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41),(.id_word,59),(.id_pair,70)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41)]
      [],
   site p2 [1,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,1,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,4),(.id_err,11),(.id_i,18),(.id_j,19),(.id_used,41)]
      []]

theorem graph2 : validates p2 (entry2).meter l2 = true := by decide +kernel

def l3 : Layout :=
  [site p3 []
      [(.id_input_ptr,0),(.id_input_len,1)]
      [],
   site p3 [0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [],
   site p3 [0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [],
   site p3 [0,0]
      [(.id_out,2),(.id_err,11),(.id_j,16),(.id_scale,18)]
      [],
   site p3 [0,1,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [],
   site p3 [0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_c,20)]
      [(.id_c,20,61)],
   site p3 [0,1,1,0,0,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [],
   site p3 [0,1,1,1]
      [(.id_err,11)]
      [],
   site p3 [0,1,1,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [],
   site p3 [0,1,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [],
   site p3 [0,1,1,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [(.id_scale,13,16)],
   site p3 [0,1,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [(.id_scale,20,16)],
   site p3 [0,1,1,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [(.id_scale,20,16),(.id_scale,13,4)],
   site p3 [0,1,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [(.id_scale,20,16),(.id_scale,20,4)],
   site p3 [0,1,1,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18)]
      [(.id_scale,20,16),(.id_scale,20,4),(.id_scale,13,2)],
   site p3 [0,1,1,0,0,0,0,0]
      [(.id_err,11)]
      [],
   site p3 [0,1,0,1]
      [(.id_err,11)]
      [],
   site p3 [0,1,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_c,20)]
      [(.id_c,20,61)],
   site p3 [0,1,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_c,20)]
      [(.id_c,20,61)],
   site p3 [0,1,0,0,0,1]
      [(.id_err,11)]
      [],
   site p3 [0,1,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_c,20)]
      [(.id_c,20,61)],
   site p3 [0,1,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_c,20)]
      [(.id_c,20,61)],
   site p3 [0,1,0,0,0,0,0,1]
      [(.id_err,11)]
      [],
   site p3 [0,1,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_v,36)]
      [],
   site p3 [0,1,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_v,36)]
      [],
   site p3 [0,1,0,0,0,0,0,0,0,1]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_next,39)]
      [(.id_scale,13,1)],
   site p3 [0,1,0,0,0,0,0,0,0,0]
      [(.id_input_ptr,0),(.id_input_len,1),(.id_out,2),(.id_err,11),(.id_i,15),(.id_j,16),(.id_carry,17),(.id_scale,18),(.id_next,39)]
      [(.id_scale,20,1)],
   site p3 [0,0,1]
      [(.id_err,11)]
      [],
   site p3 [0,0,0]
      [(.id_out,2),(.id_j,16)]
      [],
   site p3 [0,0,0,0]
      [(.id_out,2),(.id_j,16)]
      []]

theorem graph3 : validates p3 (entry3).meter l3 = true := by decide +kernel

end Codec.Typed
