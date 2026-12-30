import CodecTyped.Syntax

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def p0 : Program :=
  ⟨.id_base64_char,.id_v,
  (.branch []
    (.bin .lt (.get .id_v []) (.num 26))
    (.ret [] (.bin .add (.num 65) (.get .id_v [(4,26)])))
    (.branch []
      (.bin .lt (.get .id_v [(16,26)]) (.num 52))
      (.ret [] (.bin .sub (.bin .add (.num 97) (.get .id_v [(16,26),(4,52)])) (.num 26)))
      (.branch []
        (.bin .lt (.get .id_v [(16,26),(16,52)]) (.num 62))
        (.ret [] (.bin .sub (.bin .add (.num 48) (.get .id_v [(16,26),(16,52),(4,62)])) (.num 52)))
        (.branch []
          (.bin .eq (.get .id_v [(16,26),(16,52),(16,62)]) (.num 62))
          (.ret [] (.num 43))
          (.ret [] (.num 47))
          (.stop []))
        (.stop []))
      (.stop []))
    (.stop [])),
  (.branch [.bind false .id_triples (.bin .div (.get .id_input_len []) (.num 3)),
     .bind false .id_rem (.bin .sub (.get .id_input_len []) (.bin .mul (.get .id_triples []) (.num 3))),
     .bind true .id_out_len (.bin .mul (.get .id_triples []) (.num 4))]
    (.bin .eq (.get .id_rem []) (.num 0))
    (.stop [])
    (.stop [.set .id_out_len none [] (.bin .add (.get .id_out_len []) (.num 4))])
    (.loop [.bind false .id_out_ptr (.alloc (.get .id_out_len [])),
       .bind true .id_in_i (.num 0),
       .bind true .id_out_i (.num 0),
       .bind false .id_full_end (.bin .mul (.get .id_triples []) (.num 3))]
      (.bin .lt (.get .id_in_i []) (.get .id_full_end []))
      (.stop [.bind false .id_b0 (.load (.bin .add (.get .id_input_ptr []) (.get .id_in_i []))),
         .bind false .id_b1 (.load (.bin .add (.bin .add (.get .id_input_ptr []) (.get .id_in_i [])) (.num 1))),
         .bind false .id_b2 (.load (.bin .add (.bin .add (.get .id_input_ptr []) (.get .id_in_i [])) (.num 2))),
         .bind false .id_q0 (.bin .div (.get .id_b0 []) (.num 4)),
         .bind false .id_r0 (.bin .sub (.get .id_b0 []) (.bin .mul (.get .id_q0 []) (.num 4))),
         .bind false .id_q1 (.bin .div (.get .id_b1 []) (.num 16)),
         .bind false .id_r1 (.bin .sub (.get .id_b1 []) (.bin .mul (.get .id_q1 []) (.num 16))),
         .bind false .id_q2 (.bin .div (.get .id_b2 []) (.num 64)),
         .bind false .id_r2 (.bin .sub (.get .id_b2 []) (.bin .mul (.get .id_q2 []) (.num 64))),
         .bind false .id_v0 (.get .id_q0 []),
         .bind false .id_v1 (.bin .add (.bin .mul (.get .id_r0 []) (.num 16)) (.get .id_q1 [])),
         .bind false .id_v2 (.bin .add (.bin .mul (.get .id_r1 []) (.num 4)) (.get .id_q2 [])),
         .bind false .id_v3 (.get .id_r2 []),
         .store (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.call (.get .id_v0 [])),
         .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 1)) (.call (.get .id_v1 [])),
         .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 2)) (.call (.get .id_v2 [])),
         .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 3)) (.call (.get .id_v3 [])),
         .set .id_in_i (some 0) [] (.bin .add (.get .id_in_i []) (.num 3)),
         .set .id_out_i (some 0) [] (.bin .add (.get .id_out_i []) (.num 4))])
      (.branch []
        (.bin .eq (.get .id_rem []) (.num 1))
        (.stop [.bind false .id_b0 (.load (.bin .add (.get .id_input_ptr []) (.get .id_in_i []))),
           .bind false .id_q0 (.bin .div (.get .id_b0 []) (.num 4)),
           .bind false .id_r0 (.bin .sub (.get .id_b0 []) (.bin .mul (.get .id_q0 []) (.num 4))),
           .bind false .id_v0 (.get .id_q0 []),
           .bind false .id_v1 (.bin .mul (.get .id_r0 []) (.num 16)),
           .store (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.call (.get .id_v0 [])),
           .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 1)) (.call (.get .id_v1 [])),
           .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 2)) (.num 61),
           .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 3)) (.num 61)])
        (.branch []
          (.bin .eq (.get .id_rem [(20,1)]) (.num 2))
          (.stop [.bind false .id_b0 (.load (.bin .add (.get .id_input_ptr []) (.get .id_in_i []))),
             .bind false .id_b1 (.load (.bin .add (.bin .add (.get .id_input_ptr []) (.get .id_in_i [])) (.num 1))),
             .bind false .id_q0 (.bin .div (.get .id_b0 []) (.num 4)),
             .bind false .id_r0 (.bin .sub (.get .id_b0 []) (.bin .mul (.get .id_q0 []) (.num 4))),
             .bind false .id_q1 (.bin .div (.get .id_b1 []) (.num 16)),
             .bind false .id_r1 (.bin .sub (.get .id_b1 []) (.bin .mul (.get .id_q1 []) (.num 16))),
             .bind false .id_v0 (.get .id_q0 []),
             .bind false .id_v1 (.bin .add (.bin .mul (.get .id_r0 []) (.num 16)) (.get .id_q1 [])),
             .bind false .id_v2 (.bin .mul (.get .id_r1 []) (.num 4)),
             .store (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.call (.get .id_v0 [])),
             .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 1)) (.call (.get .id_v1 [])),
             .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 2)) (.call (.get .id_v2 [])),
             .store (.bin .add (.bin .add (.get .id_out_ptr []) (.get .id_out_i [])) (.num 3)) (.num 61)])
          (.stop [])
          (.stop []))
        (.ret [] (.bin .add (.bin .mul (.get .id_out_ptr []) (.num 4294967296)) (.get .id_out_len []))))))⟩

def p1 : Program :=
  ⟨.id_symbol,.id_x,
  (.branch []
    (.bin .ge (.get .id_x []) (.num 52))
    (.branch []
      (.bin .ge (.get .id_x [(16,52)]) (.num 62))
      (.branch []
        (.bin .eq (.get .id_x [(16,52),(16,62)]) (.num 63))
        (.ret [] (.num 47))
        (.ret [] (.num 43))
        (.stop []))
      (.ret [] (.bin .sub (.get .id_x [(16,52),(4,62)]) (.num 4)))
      (.stop []))
    (.branch []
      (.bin .ge (.get .id_x [(4,52)]) (.num 26))
      (.ret [] (.bin .add (.get .id_x [(4,52),(16,26)]) (.num 71)))
      (.ret [] (.bin .add (.get .id_x [(4,52),(4,26)]) (.num 65)))
      (.stop []))
    (.stop [])),
  (.loop [.bind false .id_out (.alloc (.bin .mul (.bin .div (.bin .add (.get .id_input_len []) (.num 2)) (.num 3)) (.num 4))),
     .bind true .id_i (.num 0),
     .bind true .id_j (.num 0),
     .bind true .id_carry (.num 0),
     .bind true .id_divisor (.num 4)]
    (.bin .lt (.get .id_i []) (.get .id_input_len []))
    (.branch [.bind false .id_octet (.load (.bin .add (.get .id_input_ptr []) (.get .id_i []))),
       .bind false .id_high (.bin .div (.get .id_octet []) (.get .id_divisor [])),
       .bind false .id_residue (.bin .sub (.get .id_octet []) (.bin .mul (.get .id_high []) (.get .id_divisor []))),
       .store (.bin .add (.get .id_out []) (.get .id_j [])) (.call (.bin .add (.get .id_carry []) (.get .id_high []))),
       .set .id_j (some 0) [] (.bin .add (.get .id_j []) (.num 1))]
      (.bin .eq (.get .id_divisor []) (.num 64))
      (.stop [.store (.bin .add (.get .id_out []) (.get .id_j [])) (.call (.get .id_residue [])),
         .set .id_j (some 0) [] (.bin .add (.get .id_j []) (.num 1)),
         .set .id_carry (some 0) [] (.num 0),
         .set .id_divisor (some 4) [] (.num 4)])
      (.stop [.set .id_carry (some 0) [] (.bin .mul (.get .id_residue []) (.bin .div (.num 64) (.get .id_divisor []))),
         .set .id_divisor (some 4) [] (.bin .mul (.get .id_divisor []) (.num 4))])
      (.stop [.set .id_i (some 0) [] (.bin .add (.get .id_i []) (.num 1))]))
    (.branch []
      (.bin .gt (.get .id_divisor []) (.num 4))
      (.branch [.store (.bin .add (.get .id_out []) (.get .id_j [])) (.call (.get .id_carry [])),
         .store (.bin .add (.bin .add (.get .id_out []) (.get .id_j [])) (.num 1)) (.num 61),
         .set .id_j (some 0) [] (.bin .add (.get .id_j []) (.num 2))]
        (.bin .eq (.get .id_divisor []) (.num 16))
        (.stop [.store (.bin .add (.get .id_out []) (.get .id_j [])) (.num 61),
           .set .id_j (some 0) [] (.bin .add (.get .id_j []) (.num 1))])
        (.stop [])
        (.stop []))
      (.stop [])
      (.ret [] (.bin .add (.bin .mul (.get .id_out []) (.num 4294967296)) (.get .id_j [])))))⟩

def p2 : Program :=
  ⟨.id_index_of,.id_c,
  (.branch []
    (.bin .eq (.get .id_c []) (.num 43))
    (.ret [] (.num 62))
    (.stop [])
    (.branch []
      (.bin .eq (.get .id_c []) (.num 47))
      (.ret [] (.num 63))
      (.stop [])
      (.branch []
        (.bin .ge (.get .id_c []) (.num 97))
        (.branch []
          (.bin .le (.get .id_c [(16,97)]) (.num 122))
          (.ret [] (.bin .sub (.get .id_c [(16,97),(17,122)]) (.num 71)))
          (.stop [])
          (.stop []))
        (.stop [])
        (.branch []
          (.bin .ge (.get .id_c []) (.num 65))
          (.branch []
            (.bin .le (.get .id_c [(16,65)]) (.num 90))
            (.ret [] (.bin .sub (.get .id_c [(16,65),(17,90)]) (.num 65)))
            (.stop [])
            (.stop []))
          (.stop [])
          (.branch []
            (.bin .ge (.get .id_c []) (.num 48))
            (.branch []
              (.bin .le (.get .id_c [(16,48)]) (.num 57))
              (.ret [] (.bin .add (.get .id_c [(16,48),(17,57)]) (.num 4)))
              (.stop [])
              (.stop []))
            (.stop [])
            (.ret [] (.num 64))))))),
  (.branch [.bind false .id_groups (.bin .div (.get .id_input_len []) (.num 4)),
     .bind false .id_out (.alloc (.bin .add (.bin .mul (.get .id_groups []) (.num 3)) (.num 1))),
     .store (.get .id_out []) (.num 1),
     .bind false .id_err (.bin .add (.bin .mul (.get .id_out []) (.num 4294967296)) (.num 1))]
    (.bin .eq (.bin .mul (.get .id_groups []) (.num 4)) (.get .id_input_len []))
    (.stop [])
    (.ret [] (.get .id_err []))
    (.loop [.bind true .id_i (.num 0),
       .bind true .id_j (.num 1)]
      (.bin .lt (.get .id_i []) (.get .id_input_len []))
      (.branch [.bind false .id_a (.call (.load (.bin .add (.get .id_input_ptr []) (.get .id_i [])))),
         .bind false .id_b (.call (.load (.bin .add (.bin .add (.get .id_input_ptr []) (.get .id_i [])) (.num 1)))),
         .bind false .id_c (.load (.bin .add (.bin .add (.get .id_input_ptr []) (.get .id_i [])) (.num 2))),
         .bind false .id_d (.load (.bin .add (.bin .add (.get .id_input_ptr []) (.get .id_i [])) (.num 3)))]
        (.bin .eq (.get .id_a []) (.num 64))
        (.ret [] (.get .id_err []))
        (.stop [])
        (.branch []
          (.bin .eq (.get .id_b []) (.num 64))
          (.ret [] (.get .id_err []))
          (.stop [])
          (.branch [.bind true .id_used (.num 3),
             .bind true .id_x (.num 0),
             .bind true .id_y (.num 0)]
            (.bin .eq (.get .id_c []) (.num 61))
            (.branch []
              (.bin .eq (.get .id_d []) (.num 61))
              (.stop [.set .id_used (some 3) [] (.num 1)])
              (.ret [] (.get .id_err []))
              (.stop []))
            (.branch [.set .id_x (some 0) [] (.call (.get .id_c [(20,61)]))]
              (.bin .eq (.get .id_x []) (.num 64))
              (.ret [] (.get .id_err []))
              (.stop [])
              (.branch []
                (.bin .eq (.get .id_d []) (.num 61))
                (.stop [.set .id_used (some 3) [] (.num 2)])
                (.branch [.set .id_y (some 0) [] (.call (.get .id_d [(20,61)]))]
                  (.bin .eq (.get .id_y []) (.num 64))
                  (.ret [] (.get .id_err []))
                  (.stop [])
                  (.stop []))
                (.stop [])))
            (.branch []
              (.bin .lt (.get .id_used []) (.num 3))
              (.branch []
                (.bin .lt (.bin .add (.get .id_i []) (.num 4)) (.get .id_input_len []))
                (.ret [] (.get .id_err []))
                (.stop [])
                (.stop []))
              (.stop [])
              (.branch [.bind false .id_word (.bin .add (.bin .add (.bin .add (.bin .mul (.get .id_a []) (.num 262144)) (.bin .mul (.get .id_b []) (.num 4096))) (.bin .mul (.get .id_x []) (.num 64))) (.get .id_y [])),
                 .bind false .id_first (.bin .div (.get .id_word []) (.num 65536)),
                 .bind false .id_pair (.bin .div (.get .id_word []) (.num 256))]
                (.bin .eq (.get .id_used []) (.num 1))
                (.branch []
                  (.bin .eq (.bin .mul (.get .id_first []) (.num 65536)) (.get .id_word []))
                  (.stop [])
                  (.ret [] (.get .id_err []))
                  (.stop []))
                (.branch []
                  (.bin .eq (.get .id_used []) (.num 2))
                  (.branch []
                    (.bin .eq (.bin .mul (.get .id_pair []) (.num 256)) (.get .id_word []))
                    (.stop [])
                    (.ret [] (.get .id_err []))
                    (.stop []))
                  (.stop [])
                  (.stop []))
                (.branch [.store (.bin .add (.get .id_out []) (.get .id_j [])) (.get .id_first [])]
                  (.bin .ge (.get .id_used []) (.num 2))
                  (.stop [.store (.bin .add (.bin .add (.get .id_out []) (.get .id_j [])) (.num 1)) (.bin .sub (.get .id_pair []) (.bin .mul (.get .id_first []) (.num 256)))])
                  (.stop [])
                  (.branch []
                    (.bin .eq (.get .id_used []) (.num 3))
                    (.stop [.store (.bin .add (.bin .add (.get .id_out []) (.get .id_j [])) (.num 2)) (.bin .sub (.get .id_word []) (.bin .mul (.get .id_pair []) (.num 256)))])
                    (.stop [])
                    (.stop [.set .id_i (some 0) [] (.bin .add (.get .id_i []) (.num 4)),
                       .set .id_j (some 1) [] (.bin .add (.get .id_j []) (.get .id_used []))]))))))))
      (.ret [.store (.get .id_out []) (.num 0)] (.bin .add (.bin .mul (.get .id_out []) (.num 4294967296)) (.get .id_j [])))))⟩

def p3 : Program :=
  ⟨.id_value_of,.id_c,
  (.branch []
    (.bin .lt (.get .id_c []) (.num 65))
    (.branch []
      (.bin .lt (.get .id_c [(4,65)]) (.num 48))
      (.branch []
        (.bin .eq (.get .id_c [(4,65),(4,48)]) (.num 43))
        (.ret [] (.num 62))
        (.branch []
          (.bin .eq (.get .id_c [(4,65),(4,48),(20,43)]) (.num 47))
          (.ret [] (.num 63))
          (.ret [] (.num 64))
          (.stop []))
        (.stop []))
      (.branch []
        (.bin .lt (.get .id_c [(4,65),(16,48)]) (.num 58))
        (.ret [] (.bin .add (.get .id_c [(4,65),(16,48),(4,58)]) (.num 4)))
        (.ret [] (.num 64))
        (.stop []))
      (.stop []))
    (.branch []
      (.bin .lt (.get .id_c [(16,65)]) (.num 91))
      (.ret [] (.bin .sub (.get .id_c [(16,65),(4,91)]) (.num 65)))
      (.branch []
        (.bin .lt (.get .id_c [(16,65),(16,91)]) (.num 97))
        (.ret [] (.num 64))
        (.branch []
          (.bin .lt (.get .id_c [(16,65),(16,91),(16,97)]) (.num 123))
          (.ret [] (.bin .sub (.get .id_c [(16,65),(16,91),(16,97),(4,123)]) (.num 71)))
          (.ret [] (.num 64))
          (.stop []))
        (.stop []))
      (.stop []))
    (.stop [])),
  (.loop [.bind false .id_out (.alloc (.bin .add (.bin .div (.bin .mul (.get .id_input_len []) (.num 3)) (.num 4)) (.num 1))),
     .store (.get .id_out []) (.num 1),
     .bind false .id_err (.bin .add (.bin .mul (.get .id_out []) (.num 4294967296)) (.num 1)),
     .bind true .id_i (.num 0),
     .bind true .id_j (.num 1),
     .bind true .id_carry (.num 0),
     .bind true .id_scale (.num 1)]
    (.bin .lt (.get .id_i []) (.get .id_input_len []))
    (.branch [.bind false .id_c (.load (.bin .add (.get .id_input_ptr []) (.get .id_i [])))]
      (.bin .eq (.get .id_c []) (.num 61))
      (.branch []
        (.bin .gt (.get .id_carry []) (.num 0))
        (.ret [] (.get .id_err []))
        (.stop [])
        (.branch []
          (.bin .eq (.get .id_scale []) (.num 16))
          (.stop [.set .id_scale (some 1) [] (.num 2)])
          (.branch []
            (.bin .eq (.get .id_scale []) (.num 4))
            (.stop [.set .id_scale (some 1) [] (.num 0)])
            (.branch []
              (.bin .eq (.get .id_scale []) (.num 2))
              (.stop [.set .id_scale (some 1) [] (.num 0)])
              (.ret [] (.get .id_err []))
              (.stop []))
            (.stop []))
          (.stop [])))
      (.branch []
        (.bin .eq (.get .id_scale []) (.num 0))
        (.ret [] (.get .id_err []))
        (.stop [])
        (.branch []
          (.bin .eq (.get .id_scale []) (.num 2))
          (.ret [] (.get .id_err []))
          (.stop [])
          (.branch [.bind false .id_v (.call (.get .id_c [(20,61)]))]
            (.bin .eq (.get .id_v []) (.num 64))
            (.ret [] (.get .id_err []))
            (.stop [])
            (.branch [.bind false .id_next (.bin .add (.bin .mul (.get .id_carry []) (.num 64)) (.get .id_v []))]
              (.bin .eq (.get .id_scale []) (.num 1))
              (.stop [.set .id_carry (some 0) [] (.get .id_next []),
                 .set .id_scale (some 1) [] (.num 64)])
              (.stop [.bind false .id_divisor (.bin .div (.get .id_scale []) (.num 4)),
                 .bind false .id_octet (.bin .div (.get .id_next []) (.get .id_divisor [])),
                 .store (.bin .add (.get .id_out []) (.get .id_j [])) (.get .id_octet []),
                 .set .id_j (some 1) [] (.bin .add (.get .id_j []) (.num 1)),
                 .set .id_carry (some 0) [] (.bin .sub (.get .id_next []) (.bin .mul (.get .id_octet []) (.get .id_divisor []))),
                 .set .id_scale (some 1) [] (.get .id_divisor [])])
              (.stop [])))))
      (.stop [.set .id_i (some 0) [] (.bin .add (.get .id_i []) (.num 1))]))
    (.branch []
      (.bin .gt (.get .id_scale []) (.num 1))
      (.ret [] (.get .id_err []))
      (.stop [])
      (.ret [.store (.get .id_out []) (.num 0)] (.bin .add (.bin .mul (.get .id_out []) (.num 4294967296)) (.get .id_j [])))))⟩

def program : Tool → Program
  | .encode => p0
  | .streamEncode => p1
  | .decode => p2
  | .streamDecode => p3

theorem well_formed (t : Tool) : wellFormed (program t) = true := by
  cases t <;> decide +kernel

end Codec.Typed
