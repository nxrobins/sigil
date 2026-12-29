import DirectCalls.Protocol

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Tool Byte)
open Codec.Typed (schedule)

def position (t : Tool) (d : Definition) (xs : Array Byte) (b k : Nat) :=
  run (supply t d) false (entry t).meter k (begin xs b)

def point (t : Tool) (d : Definition) (xs : Array Byte) (b k i : Nat) :=
  cut (supply t d) (entry t).meter (position t d xs b k) i

theorem block_position {t d} (ok : implementsLaw t d = true) (xs b k) :
    position t d xs b k = reached t xs b k := by
  rw [position,supplies ok]
  rfl

theorem before_op {t d} (ok : implementsLaw t d = true) (xs b k i) :
    point t d xs b k i = cut (real t) (entry t).meter (reached t xs b k) i := by
  rw [point,block_position ok,supplies ok]

theorem protection {t d} (ok : implementsLaw t d = true) {xs : Array Byte}
    (hx : xs.size ≤ t.limit) (b k i) :
    let u := point t d xs b k i
    u.phase ≠ .fault ∧ u.phase ≠ .noSpace ∧ Allowed t xs b u.world ∧
    Codec.Typed.Same (Codec.Typed.observe t xs b k i) u ∧
    (∀ ys, readResult u = some ys ↔
      (schedule t xs).fee ≤ b ∧ (schedule t xs).ticks ≤ k ∧ ys = t.compute xs.toList) := by
  have h := Codec.Typed.endpoint t b hx
  have done :
      (∃ y, (reached t xs b (schedule t xs).ticks).phase = .done y) ∨
      (reached t xs b (schedule t xs).ticks).phase = .exhausted := by
    by_cases paid : (schedule t xs).fee ≤ b
    · exact .inl ⟨_,(h.full paid).2.1⟩
    exact .inr (h.short (by omega)).1
  obtain ⟨a,c,_⟩ := Codec.Loops.never_failed done k i
  rw [before_op ok]
  exact ⟨a,c,every_prefix ..,(Codec.Typed.connected t).cuts ..,h.visible k i⟩

-- All local reads are from the old frame, including d = src. No access
-- to caller memory, pending effects or any other local is transferred.
def returned (s : State) (dst x y : Nat) :=
  {s with regs := put s.regs dst y,world.log := .call x y :: s.world.log}

theorem frame (s dst x y) :
    let v := returned s dst x y
    v.world.input = s.world.input ∧ v.world.output = s.world.output ∧
    v.world.credit = s.world.credit ∧ v.phase = s.phase ∧
    v.regs dst = some y ∧ ∀ j, j ≠ dst → v.regs j = s.regs j := by
  simp [returned,put]
  intro j ne
  exact fun h => (ne h).elim

theorem precondition {t d} (ok : implementsLaw t d = true) (s : State) {pc}
    (live : s.phase = .live pc) (dst i src)
    (good : (act (supply t d) s (.call dst i src)).phase ≠ .fault) :
    i = 0 ∧ ∃ x, s.regs src = some x ∧ x < domain t ∧
      invoke d.code x = some (summary t x) ∧
      act (supply t d) s (.call dst i src) = returned s dst x (summary t x) := by
  rw [supplies ok,agree] at good ⊢
  cases i with
  | succ i =>
    cases h : s.regs src <;> simp [act,live,h,fault] at good
  | zero =>
    cases h : s.regs src with
    | none => simp [act,live,h,fault] at good
    | some x =>
      by_cases hx : x < domain t
      · refine ⟨rfl,x,rfl,hx,(responds ok hx).2.1,?_⟩
        simp [act,live,h,spec,checkedCall,hx,returned]
      simp [act,live,h,spec,checkedCall,hx,fault] at good

theorem op_cut {t d xs b k pc blk}
    (live : (position t d xs b k).phase = .live pc)
    (read : (entry t).meter.blocks[pc]? = some blk) {pre op rest}
    (splitAt : blk.ops = pre ++ op :: rest) :
    point t d xs b k (pre.length+1) =
      act (supply t d) (point t d xs b k pre.length) op := by
  simp only [point,cut,live,read,splitAt,List.take_append,List.take_length,
    List.take_of_length_le (Nat.le_succ _),Nat.add_sub_cancel_left,Nat.sub_self,
    List.take_succ_cons,List.take_zero,List.append_nil,List.foldl_append,
    List.foldl_cons,List.foldl_nil,perform]

theorem all_calls {t d} (ok : implementsLaw t d = true) {xs : Array Byte}
    (hx : xs.size ≤ t.limit) {b k pc blk}
    (live : (position t d xs b k).phase = .live pc)
    (read : (entry t).meter.blocks[pc]? = some blk) {pre dst i src rest}
    (splitAt : blk.ops = pre ++ .call dst i src :: rest)
    (attempt : (point t d xs b k pre.length).phase = .live pc) :
    let s := point t d xs b k pre.length
    i = 0 ∧ ∃ x, s.regs src = some x ∧ x < domain t ∧
      invoke d.code x = some (summary t x) ∧
      point t d xs b k (pre.length+1) = returned s dst x (summary t x) := by
  have clean := (protection ok hx b k (pre.length+1)).1
  rw [op_cut live read splitAt] at clean ⊢
  exact precondition ok _ attempt _ _ _ clean

end DirectCalls
