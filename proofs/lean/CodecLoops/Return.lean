import CodecLoops.Steps

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem binary {r : Regs} (d i j : Nat) {x y z} {op : Binary}
    (a : r i = some x) (b : r j = some y) (c : compute op x y = some z) :
    evaluate r (.bin op d i j) = some (put r d z) := by
  simp [evaluate,a,b,c]

theorem last {xs : Array Byte} {ys : Bytes} {r : Regs} {cap b log}
    (page : 1024+xs.size+cap ≤ 65536) (dst : r 2 = some (delta xs))
    (len : r 10 = some cap) :
    returns xs ys cap b log (advance .streamEncode 1 (active 9 r xs ys cap b log)) := by
  have mul := pack_ok (p := delta xs) (by unfold delta; omega)
  have add := add_ok (p := delta xs) (n := cap) (by unfold delta; omega) (by omega)
  have e : evaluate (put r 53 4294967296) (.bin .mul 52 2 53) =
      some (put (put r 53 4294967296) 52 (delta xs * 4294967296)) := by
    simp [evaluate,lookup,dst,mul]
  let a := put (put r 53 4294967296) 52 (delta xs * 4294967296)
  have f : evaluate a (.bin .add 51 52 10) = some (put a 51 (packed xs cap)) := by
    exact binary 51 52 10 rfl (by simp [a,lookup,len]) add
  dsimp only [a] at f
  change returns xs ys cap b log
    (finish (perform (spec .streamEncode) true (perform (spec .streamEncode) true
      (active 9 (put r 53 4294967296) xs ys cap b log) (.bin .mul 52 2 53))
      (.bin .add 51 52 10)) (.ret 51))
  simp only [perform,act,active,e,f,finish,returns,closed]
  exact ⟨put a 51 (packed xs cap),rfl⟩

theorem lastBlock {xs : Array Byte} {ys : Bytes} {r : Regs} {cap b log}
    (page : 1024+xs.size+cap ≤ 65536) (dst : r 12 = some (delta xs))
    (len : r 7 = some cap) :
    returns xs ys cap b log (advance .encode 1 (active 9 r xs ys cap b log)) := by
  have mul := pack_ok (p := delta xs) (by unfold delta; omega)
  have add := add_ok (p := delta xs) (n := cap) (by unfold delta; omega) (by omega)
  have e : evaluate (put r 145 4294967296) (.bin .mul 144 12 145) =
      some (put (put r 145 4294967296) 144 (delta xs * 4294967296)) := by
    simp [evaluate,lookup,dst,mul]
  let a := put (put r 145 4294967296) 144 (delta xs * 4294967296)
  have f : evaluate a (.bin .add 143 144 7) = some (put a 143 (packed xs cap)) := by
    exact binary 143 144 7 rfl (by simp [a,lookup,len]) add
  dsimp only [a] at f
  change returns xs ys cap b log
    (finish (perform (spec .encode) true (perform (spec .encode) true
      (active 9 (put r 145 4294967296) xs ys cap b log) (.bin .mul 144 12 145))
      (.bin .add 143 144 7)) (.ret 143))
  simp only [perform,act,active,e,f,finish,returns,closed]
  exact ⟨put a 143 (packed xs cap),rfl⟩

-- Both return blocks are at PC 9. Expose the state before the
-- final block so the proof can certify the first halt time.
def pending (t : Tool) (xs : Array Byte) (ys : Bytes) (cap b : Nat)
    (log : History) (s : State) : Prop :=
  ∃ r, s = active 9 r xs ys cap b log ∧
    r (if t = .encode then 12 else 2) = some (delta xs) ∧
    r (if t = .encode then 7 else 10) = some cap

end Codec.Loops
