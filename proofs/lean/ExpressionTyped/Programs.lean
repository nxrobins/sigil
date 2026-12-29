import ExpressionTyped.Syntax

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def p0 : Program :=
  ⟨(.loop [.bind false .id_buf (.alloc (.bin .add (.get .id_input_len []) (.num 21))),
     .store (.get .id_buf []) (.num 1),
     .bind false .id_bad (.bin .add (.bin .mul (.get .id_buf []) (.num 4294967296)) (.num 1)),
     .bind false .id_stack (.bin .add (.get .id_buf []) (.num 21)),
     .bind true .id_sp (.get .id_stack []),
     .bind true .id_i (.num 0)]
    (.bin .lt (.get .id_i []) (.get .id_input_len []))
    (.branch [.bind false .id_tag (.load (.bin .add (.get .id_input_ptr []) (.get .id_i []))),
       .set .id_i (some 0) [] (.bin .add (.get .id_i []) (.num 1))]
      (.bin .eq (.get .id_tag []) (.num 0))
      (.branch []
        (.bin .gt (.bin .add (.get .id_i []) (.num 8)) (.get .id_input_len []))
        (.ret [] (.get .id_bad []))
        (.stop [])
        (.loop [.bind false .id_end (.bin .add (.get .id_i []) (.num 8))]
          (.bin .lt (.get .id_i []) (.get .id_end []))
          (.stop [.store (.get .id_sp []) (.load (.bin .add (.get .id_input_ptr []) (.get .id_i []))),
             .set .id_i (some 0) [] (.bin .add (.get .id_i []) (.num 1)),
             .set .id_sp none [] (.bin .add (.get .id_sp []) (.num 1))])
          (.stop [])))
      (.branch []
        (.bin .eq (.get .id_sp []) (.get .id_stack []))
        (.ret [] (.get .id_bad []))
        (.stop [])
        (.loop [.bind true .id_right (.num 0),
           .bind false .id_top (.bin .sub (.get .id_sp []) (.num 8))]
          (.bin .gt (.get .id_sp []) (.get .id_top []))
          (.stop [.set .id_sp none [] (.bin .sub (.get .id_sp []) (.num 1)),
             .set .id_right (some 0) [] (.bin .add (.bin .mul (.get .id_right []) (.num 256)) (.load (.get .id_sp [])))])
          (.branch [.bind true .id_value (.num 0)]
            (.bin .lt (.get .id_tag [(20,0)]) (.num 3))
            (.stop [.set .id_value (some 0) [] (.bin .sub (.bin .sub (.num 1) (.get .id_tag [(20,0),(4,3)])) (.get .id_right []))])
            (.branch []
              (.bin .eq (.get .id_sp []) (.get .id_stack []))
              (.ret [] (.get .id_bad []))
              (.stop [])
              (.loop [.bind true .id_left (.num 0),
                 .bind false .id_next (.bin .sub (.get .id_sp []) (.num 8))]
                (.bin .gt (.get .id_sp []) (.get .id_next []))
                (.stop [.set .id_sp none [] (.bin .sub (.get .id_sp []) (.num 1)),
                   .set .id_left (some 0) [] (.bin .add (.bin .mul (.get .id_left []) (.num 256)) (.load (.get .id_sp [])))])
                (.branch []
                  (.bin .eq (.get .id_tag [(20,0),(16,3)]) (.num 3))
                  (.stop [.set .id_value (some 0) [] (.bin .add (.get .id_left []) (.get .id_right []))])
                  (.branch []
                    (.bin .eq (.get .id_tag [(20,0),(16,3),(20,3)]) (.num 4))
                    (.stop [.set .id_value (some 0) [] (.bin .sub (.get .id_left []) (.get .id_right []))])
                    (.branch []
                      (.bin .eq (.get .id_tag [(20,0),(16,3),(20,3),(20,4)]) (.num 5))
                      (.stop [.set .id_value (some 0) [] (.bin .mul (.get .id_left []) (.get .id_right []))])
                      (.branch []
                        (.bin .eq (.get .id_tag [(20,0),(16,3),(20,3),(20,4),(20,5)]) (.num 6))
                        (.stop [.set .id_value (some 0) [] (.bin .band (.get .id_left []) (.get .id_right []))])
                        (.branch []
                          (.bin .eq (.get .id_tag [(20,0),(16,3),(20,3),(20,4),(20,5),(20,6)]) (.num 7))
                          (.stop [.set .id_value (some 0) [] (.bin .bor (.get .id_left []) (.get .id_right []))])
                          (.branch []
                            (.bin .eq (.get .id_tag [(20,0),(16,3),(20,3),(20,4),(20,5),(20,6),(20,7)]) (.num 8))
                            (.stop [.set .id_value (some 0) [] (.bin .sub (.bin .bor (.get .id_left []) (.get .id_right [])) (.bin .band (.get .id_left []) (.get .id_right [])))])
                            (.ret [] (.get .id_bad []))
                            (.stop []))
                          (.stop []))
                        (.stop []))
                      (.stop []))
                    (.stop []))
                  (.stop []))))
            (.loop [.bind false .id_dest (.bin .add (.get .id_sp []) (.num 8))]
              (.bin .lt (.get .id_sp []) (.get .id_dest []))
              (.stop [.store (.get .id_sp []) (.bin .band (.get .id_value []) (.num 255)),
                 .set .id_value (some 0) [] (.bin .shr (.get .id_value []) (.num 8)),
                 .set .id_sp none [] (.bin .add (.get .id_sp []) (.num 1))])
              (.stop [])))))
      (.stop []))
    (.branch []
      (.bin .eq (.get .id_sp []) (.bin .add (.get .id_stack []) (.num 8)))
      (.loop [.bind true .id_answer (.num 0)]
        (.bin .gt (.get .id_sp []) (.get .id_stack []))
        (.stop [.set .id_sp none [] (.bin .sub (.get .id_sp []) (.num 1)),
           .set .id_answer (some 0) [] (.bin .add (.bin .mul (.get .id_answer []) (.num 256)) (.load (.get .id_sp [])))])
        (.branch [.bind true .id_acc (.get .id_answer [])]
          (.bin .gt (.get .id_answer []) (.num 0))
          (.stop [.set .id_acc (some 0) [] (.bin .sub (.num 0) (.get .id_answer []))])
          (.stop [])
          (.loop [.bind true .id_start (.bin .add (.get .id_buf []) (.num 19)),
             .store (.bin .add (.get .id_start []) (.num 1)) (.num 10),
             .store (.get .id_start []) (.bin .sub (.num 48) (.bin .remS (.get .id_acc []) (.num 10))),
             .set .id_acc (some 0) [] (.bin .divS (.get .id_acc []) (.num 10))]
            (.bin .lt (.get .id_acc []) (.num 0))
            (.stop [.set .id_start none [] (.bin .sub (.get .id_start []) (.num 1)),
               .store (.get .id_start []) (.bin .sub (.num 48) (.bin .remS (.get .id_acc []) (.num 10))),
               .set .id_acc (some 0) [] (.bin .divS (.get .id_acc []) (.num 10))])
            (.branch []
              (.bin .lt (.get .id_answer []) (.num 0))
              (.stop [.set .id_start none [] (.bin .sub (.get .id_start []) (.num 1)),
                 .store (.get .id_start []) (.num 45)])
              (.stop [])
              (.ret [] (.bin .add (.bin .mul (.get .id_start []) (.num 4294967296)) (.bin .sub (.get .id_stack []) (.get .id_start []))))))))
      (.ret [] (.get .id_bad []))
      (.stop [])))⟩

def p1 : Program :=
  ⟨(.loop [.bind false .id_buf (.alloc (.bin .add (.bin .mul (.get .id_input_len []) (.num 3)) (.num 37))),
     .store (.get .id_buf []) (.num 1),
     .bind false .id_bad (.bin .add (.bin .mul (.get .id_buf []) (.num 4294967296)) (.num 1)),
     .bind true .id_i (.num 0),
     .bind true .id_height (.num 0),
     .bind true .id_pc (.bin .add (.get .id_buf []) (.num 36))]
    (.bin .lt (.get .id_i []) (.get .id_input_len []))
    (.branch [.bind false .id_tag (.load (.bin .add (.get .id_input_ptr []) (.get .id_i []))),
       .set .id_i (some 0) [] (.bin .add (.get .id_i []) (.num 1))]
      (.bin .eq (.get .id_tag []) (.num 0))
      (.branch []
        (.bin .gt (.bin .add (.get .id_i []) (.num 8)) (.get .id_input_len []))
        (.ret [] (.get .id_bad []))
        (.stop [])
        (.loop [.bind true .id_n (.num 0),
           .bind true .id_j (.bin .add (.get .id_i []) (.num 8))]
          (.bin .gt (.get .id_j []) (.get .id_i []))
          (.stop [.set .id_j (some 0) [] (.bin .sub (.get .id_j []) (.num 1)),
             .set .id_n (some 0) [] (.bin .add (.bin .mul (.get .id_n []) (.num 256)) (.load (.bin .add (.get .id_input_ptr []) (.get .id_j []))))])
          (.loop [.set .id_i (some 0) [] (.bin .add (.get .id_i []) (.num 8)),
             .store (.get .id_pc []) (.num 66),
             .set .id_pc none [] (.bin .add (.get .id_pc []) (.num 1)),
             .bind false .id_end (.bin .add (.get .id_pc []) (.num 9))]
            (.bin .lt (.get .id_pc []) (.get .id_end []))
            (.stop [.store (.get .id_pc []) (.bin .add (.num 128) (.bin .band (.get .id_n []) (.num 127))),
               .set .id_n (some 0) [] (.bin .shr (.get .id_n []) (.num 7)),
               .set .id_pc none [] (.bin .add (.get .id_pc []) (.num 1))])
            (.stop [.store (.get .id_pc []) (.bin .band (.get .id_n []) (.num 127)),
               .set .id_pc none [] (.bin .add (.get .id_pc []) (.num 1)),
               .set .id_height (some 0) [] (.bin .add (.get .id_height []) (.num 1))]))))
      (.branch []
        (.bin .eq (.get .id_height []) (.num 0))
        (.ret [] (.get .id_bad []))
        (.stop [])
        (.branch []
          (.bin .lt (.get .id_tag [(20,0)]) (.num 3))
          (.branch [.store (.get .id_pc []) (.num 66),
             .store (.bin .add (.get .id_pc []) (.num 1)) (.num 127)]
            (.bin .eq (.get .id_tag [(20,0),(4,3)]) (.num 1))
            (.stop [.store (.bin .add (.get .id_pc []) (.num 2)) (.num 126)])
            (.stop [.store (.bin .add (.get .id_pc []) (.num 2)) (.num 133)])
            (.stop [.set .id_pc none [] (.bin .add (.get .id_pc []) (.num 3))]))
          (.branch []
            (.bin .lt (.get .id_height []) (.num 2))
            (.ret [] (.get .id_bad []))
            (.stop [])
            (.branch []
              (.bin .lt (.get .id_tag [(20,0),(16,3)]) (.num 6))
              (.stop [.store (.get .id_pc []) (.bin .add (.get .id_tag [(20,0),(16,3),(4,6)]) (.num 121))])
              (.branch []
                (.bin .gt (.get .id_tag [(20,0),(16,3),(16,6)]) (.num 8))
                (.ret [] (.get .id_bad []))
                (.stop [.store (.get .id_pc []) (.bin .add (.get .id_tag [(20,0),(16,3),(16,6),(17,8)]) (.num 125))])
                (.stop []))
              (.stop [.set .id_height (some 0) [] (.bin .sub (.get .id_height []) (.num 1)),
                 .set .id_pc none [] (.bin .add (.get .id_pc []) (.num 1))])))
          (.stop [])))
      (.stop []))
    (.branch []
      (.bin .eq (.get .id_height []) (.num 1))
      (.ret [.store (.bin .add (.get .id_buf []) (.num 0)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 1)) (.num 97),
         .store (.bin .add (.get .id_buf []) (.num 2)) (.num 115),
         .store (.bin .add (.get .id_buf []) (.num 3)) (.num 109),
         .store (.bin .add (.get .id_buf []) (.num 4)) (.num 1),
         .store (.bin .add (.get .id_buf []) (.num 5)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 6)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 7)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 8)) (.num 1),
         .store (.bin .add (.get .id_buf []) (.num 9)) (.num 5),
         .store (.bin .add (.get .id_buf []) (.num 10)) (.num 1),
         .store (.bin .add (.get .id_buf []) (.num 11)) (.num 96),
         .store (.bin .add (.get .id_buf []) (.num 12)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 13)) (.num 1),
         .store (.bin .add (.get .id_buf []) (.num 14)) (.num 126),
         .store (.bin .add (.get .id_buf []) (.num 15)) (.num 3),
         .store (.bin .add (.get .id_buf []) (.num 16)) (.num 2),
         .store (.bin .add (.get .id_buf []) (.num 17)) (.num 1),
         .store (.bin .add (.get .id_buf []) (.num 18)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 19)) (.num 7),
         .store (.bin .add (.get .id_buf []) (.num 20)) (.num 8),
         .store (.bin .add (.get .id_buf []) (.num 21)) (.num 1),
         .store (.bin .add (.get .id_buf []) (.num 22)) (.num 4),
         .store (.bin .add (.get .id_buf []) (.num 23)) (.num 101),
         .store (.bin .add (.get .id_buf []) (.num 24)) (.num 118),
         .store (.bin .add (.get .id_buf []) (.num 25)) (.num 97),
         .store (.bin .add (.get .id_buf []) (.num 26)) (.num 108),
         .store (.bin .add (.get .id_buf []) (.num 27)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 28)) (.num 0),
         .store (.bin .add (.get .id_buf []) (.num 29)) (.num 10),
         .bind false .id_body (.bin .sub (.bin .sub (.get .id_pc []) (.get .id_buf [])) (.num 34)),
         .bind false .id_size (.bin .add (.get .id_body []) (.num 3)),
         .store (.bin .add (.get .id_buf []) (.num 30)) (.bin .add (.num 128) (.bin .band (.get .id_size []) (.num 127))),
         .store (.bin .add (.get .id_buf []) (.num 31)) (.bin .shr (.get .id_size []) (.num 7)),
         .store (.bin .add (.get .id_buf []) (.num 32)) (.num 1),
         .store (.bin .add (.get .id_buf []) (.num 33)) (.bin .add (.num 128) (.bin .band (.get .id_body []) (.num 127))),
         .store (.bin .add (.get .id_buf []) (.num 34)) (.bin .shr (.get .id_body []) (.num 7)),
         .store (.bin .add (.get .id_buf []) (.num 35)) (.num 0),
         .store (.get .id_pc []) (.num 11)] (.bin .add (.bin .mul (.get .id_buf []) (.num 4294967296)) (.bin .sub (.bin .add (.get .id_pc []) (.num 1)) (.get .id_buf []))))
      (.ret [] (.get .id_bad []))
      (.stop [])))⟩

def program : Guest → Program | .interpreter => p0 | .compiler => p1

theorem scope (g : Guest) : wellFormed (program g) = true := by
  cases g <;> decide +kernel

end ExpressionTyped
