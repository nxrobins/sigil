import CodecDecode.Base

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def returned (r : Regs) (xs : Array Byte) (ys : Bytes) (cap b : Nat)
    (v : Nat) (log : History) : State :=
  ⟨.done v,r,⟨xs,some (filled ys cap),b,.returned v::log⟩⟩

macro "retStep" "[" hs:term,* "]" : tactic =>
  `(tactic| simp (config := {maxSteps := 800000}) (disch :=
       first | omega | (simp only [List.length_append,List.length_cons,List.length_nil] <;> omega))
       [advance,run,begin,active,step,entry,entry2,entry3,List.getElem?_cons,
         block,perform,act,evaluate,compute,guard,Store.base,lookup,if_pos,if_neg,finish,
         delta,charge,spec,checkedCall,summary,Tool.encoder,domain,size,resetTag,returned,packed,
         Nat.add_sub_cancel_left,Fin.ofNat_val_eq_self,pack_ok,add_ok,$[$hs:term],*])

variable {xs : Array Byte} {ys : Bytes} {cap b : Nat} {r : Regs} {log : History}

theorem ok6 (room : ys.length < cap) (page : 1024+xs.size+cap ≤ 65536)
    (dst : r 4 = some (delta xs)) (off : r 19 = some (ys.length+1)) :
    ∃ u, advance .decode 1 (active 6 r xs (1::ys) cap b log) =
      returned u xs (0::ys) cap b (packed xs (ys.length+1)) (.write (delta xs) 0 :: log) := by
  retStep [dst,off,Nat.mul_comm _ 4294967296]

theorem ok29 (room : ys.length < cap) (page : 1024+xs.size+cap ≤ 65536)
    (dst : r 2 = some (delta xs)) (off : r 16 = some (ys.length+1)) :
    ∃ u, advance .streamDecode 1 (active 29 r xs (1::ys) cap b log) =
      returned u xs (0::ys) cap b (packed xs (ys.length+1)) (.write (delta xs) 0 :: log) := by
  retStep [dst,off,Nat.mul_comm _ 4294967296]

theorem errorTag (room : ys.length < cap) (page : 1024+xs.size+cap ≤ 65536) :
    readResult (returned r xs (1::ys) cap b (packed xs 1) log) = some [1] := by
  have hi : packed xs 1 / 2^32 = 1024 + xs.size := by
    unfold packed
    rw [Nat.mul_comm,show (4294967296 : Nat) = 2^32 by rfl,Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt (by decide : 1 < 2^32),Nat.add_zero]
  have low : packed xs 1 % 2^32 = 1 := by
    unfold packed
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide : 1 < 2^32)]
  have top : packed xs 1 < 2^63 := by unfold packed; omega
  have fit : (1::ys).length ≤ cap := room
  have full : 1 ≤ cap := by omega
  simp only [returned,readResult,Store.base,hi,low,top,size fit,full,Option.bind_some,
    guard,true_and,bind,pure,if_true]
  simp [filled,List.mapM_cons]

def Report.bytes (z : Report) := if z.ok then 0::z.data else 1::z.data
def Report.exitLog (z : Report) (xs : Array Byte) : History :=
  if z.ok then .write (delta xs) 0::z.log else z.log
def Report.word (z : Report) (xs : Array Byte) := packed xs (tag z.result).length
def Report.history (z : Report) (xs : Array Byte) := Event.returned (z.word xs)::z.exitLog xs

theorem deliver {t : Tool} (kind : t = .decode ∨ t = .streamDecode)
    (page : 1024+xs.size+cap ≤ 65536) {z : Report} (room : z.data.length < cap)
    (h : terminal t z xs r) :
    ∃ u, advance t 1 (active z.pc r xs (1::z.data) cap b z.log) =
      returned u xs z.bytes cap b (z.word xs) (z.exitLog xs) := by
  unfold terminal at h
  cases ok : z.ok
  · simp only [ok,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨err,pc⟩ := h
    refine ⟨r,?_⟩
    simp only [Report.bytes,Report.word,Report.result,Report.exitLog,ok,tag,
      Bool.false_eq_true,↓reduceIte,List.length_singleton]
    rcases kind with rfl|rfl
    · simp at pc
      rcases pc with h|h|h|h|h|h|h|h|h <;> rw [h] <;> dw [returned,err]
    simp at pc
    rcases pc with h|h|h|h|h|h <;> rw [h] <;> dw [returned,err]
  simp only [Report.bytes,Report.word,Report.result,Report.exitLog,ok,tag,
    ↓reduceIte,List.length_cons]
  rcases kind with rfl|rfl
  · simp [ok] at h
    rw [h.1]
    exact ok6 room page h.2.1 h.2.2
  simp [ok] at h
  rw [h.1]
  exact ok29 room page h.2.1 h.2.2

theorem visibleTag {z : Report} (room : z.data.length < cap)
    (page : 1024+xs.size+cap ≤ 65536) :
    readResult (returned r xs z.bytes cap b (z.word xs) (z.exitLog xs)) =
      some (tag z.result) := by
  cases ok : z.ok <;>
    simp only [Report.bytes,Report.word,Report.result,Report.exitLog,ok,tag,
      Bool.false_eq_true,↓reduceIte]
  · exact errorTag room page
  exact exposes r b _ (ys := 0::z.data) room page

end Codec.Decoders
