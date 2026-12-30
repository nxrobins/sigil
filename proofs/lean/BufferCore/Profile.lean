import BufferCore.Emit
import BufferCore.Prefixes

namespace BufferCore

inductive Tool where
  | reverse | upper | sort
deriving DecidableEq, Repr

def Tool.program : Tool → Program
  | .reverse => BufferCore.reverse
  | .upper => BufferCore.upper
  | .sort => BufferCore.sort

def Tool.answer : Tool → Array UInt8 → Array UInt8
  | .reverse => Transform.spec .backwards
  | .upper => Transform.spec .uppercase
  | .sort => Counting.sorted

def Tool.ptr : Tool → Array UInt8 → Nat
  | .sort => Counting.out
  | _ => Transform.ptr

def Tool.cost : Tool → Array UInt8 → Nat
  | .sort => Counting.price
  | _ => fun xs => xs.size + 1

def Tool.clock : Tool → Array UInt8 → Nat
  | .sort => Counting.clock
  | _ => fun xs => 5*xs.size + 3

def matchesTool (t : Tool) (s : Sections) : Bool := accepts t.program s

theorem unique {a b s} (left : matchesTool a s = true) (right : matchesTool b s = true) :
    a = b := by
  have e := congrArg List.length ((checked left).2.1.symm.trans (checked right).2.1)
  cases a <;> cases b <;> first | rfl | exact False.elim ((by decide +kernel : ¬ _) e)

theorem all_tools (t : Tool) (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    Correct t.program xs (t.answer xs) (t.ptr xs) (t.cost xs) (t.clock xs) := by
  cases t with
  | reverse => exact Transform.verified .backwards xs hx
  | upper => exact Transform.verified .uppercase xs hx
  | sort => exact (Counting.verified xs hx).1

theorem bounds (t : Tool) (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    (t.answer xs).size = xs.size ∧ t.ptr xs + xs.size ≤ 10240 ∧
    t.cost xs ≤ 9731 ∧ t.clock xs ≤ 31751 := by
  constructor
  · cases t with
    | reverse => exact Transform.length .backwards xs
    | upper => exact Transform.length .uppercase xs
    | sort => exact (Counting.specification xs).1
  cases t <;> simp only [Tool.ptr,Tool.cost,Tool.clock,Counting.clock,Counting.price,
    Counting.out,Transform.ptr,base] <;> omega

/-- A closed claim for the exact three projected stages. The source, host,
    CSIR and emitted binary are not covered by this AIR theorem. -/
structure Claims (t : Tool) (s : Sections) : Prop where
  images : t.program.wf = true ∧ s.a0 = t.program.words ∧
    s.a1 = s.a0 ∧ s.a2 = t.program.meter.words
  result : ∀ xs : Array UInt8, xs.size ≤ 4096 →
    Correct t.program xs (t.answer xs) (t.ptr xs) (t.cost xs) (t.clock xs)
  instructions : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b k n (metered : Bool),
    let q := if metered then t.program.meter else t.program
    let u := partialBlock q (run q (!metered) k (start xs b)) n
    Legal xs b u.world ∧ Protected xs b u.world ∧ ¬Failed u
  allocation : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b k n (metered : Bool),
    let q := if metered then t.program.meter else t.program
    let u := partialBlock q (run q (!metered) k (start xs b)) n
    u.world.heap.top ≤ t.ptr xs + xs.size ∧ t.ptr xs + xs.size ≤ 10240
  execution : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b k, t.clock xs ≤ k →
    let u := run t.program.meter false k (start xs b)
    if t.cost xs ≤ b then
      ∃ v, u.phase = .done v ∧ output u.world.heap v = some (t.answer xs) ∧
        v.toNat = 4294967296 * t.ptr xs + xs.size ∧ u.world.fuel + t.cost xs = b ∧
        u.world.heap.top = t.ptr xs + xs.size ∧ u.world.heap.top ≤ 10240
    else
      let full := run t.program.meter false k (start xs (t.cost xs))
      u.phase = .refused ∧ u.world.fuel = 0 ∧
        replay xs b (.refused :: strip (t.cost xs-b) full.world.log) = some u.world
  sorting : t = .sort → ∀ xs, (t.answer xs).toList.Pairwise (· ≤ ·) ∧
    ∀ v, (t.answer xs).toList.count v = xs.toList.count v

theorem sound {t s} (h : matchesTool t s = true) : Claims t s := by
  refine ⟨checked h,all_tools t,fun xs hx => instruction_prefix (all_tools t xs hx) hx,?_,?_,?_⟩
  · intro xs hx b k n m
    have cap := Allocation.peak (all_tools t xs hx) b k n m
    rw [(bounds t xs hx).1] at cap
    exact ⟨cap,(bounds t xs hx).2.1⟩
  · intro xs hx b k hk
    have ok := all_tools t xs hx
    have final := (ok b).2 k hk
    dsimp only at final ⊢
    rw [meter_agrees,meter_agrees]
    split
    · rename_i paid
      rw [if_pos paid] at final
      obtain ⟨⟨done,f,_,top,_⟩,out⟩ := final
      obtain ⟨size,small,_⟩ := bounds t xs hx
      rw [size] at top
      exact ⟨_,done,out,by rw [size,packed_exact (by omega) hx],by omega,top,by omega⟩
    · rename_i short
      rw [if_neg short] at final
      exact ⟨final.1,final.2.1,refused_world ok (by omega) hk⟩
  · rintro rfl xs
    exact (Counting.specification xs).2

end BufferCore
