import CodecWasm.Header
import CodecWasm.Emit

namespace CodecWasm
open Functional.Wasm (Kind Bytes Inst u signed sized kindByte vec)
open Functional.Wasm.Spec (Immediate opcode fitsAtom atom_bytes blockByte loopByte ifByte
  elseByte endByte emptyByte BU Section customId Custom codeId VectorOf Local Sized
  derives_vec derives_section derives_u custom_bytes localBits)

-- Share the pilot's pinned scalar and branch productions. The
-- extensions below are explicit. The i64 store8 has the same alignment
-- and offset production as the i32 load8_u, with a different opcode.
def common : Ins → Option Inst
  | .get i => some (.get i)
  | .set i => some (.set i)
  | .int n => some (.const32 n)
  | .long n => some (.const64 n)
  | .add => some .add
  | .mul => some .mul
  | .ltS => some .ltS
  | .eq => some .eq
  | .eqz => some .eqz
  | .wrap => some .wrap
  | .extend => some .extend
  | .load8 => some .load8
  | .call i => some (.call i)
  | .br i => some (.br i)
  | .brIf i => some (.brIf i)
  | .ret => some .ret
  | .unreachable | .gtS | .divS | .sub | .leS | .geS | .store8 => none

inductive Atom : Ins → Bytes → Prop where
  | old {i j args} : common i = some j → Immediate j args → Atom i (opcode j :: args)
  | div : Atom .divS [0x7f]
  | gt : Atom .gtS [0x55]
  | unreachable : Atom .unreachable [0]
  | sub : Atom .sub [0x7d]
  | le : Atom .leS [0x57]
  | ge : Atom .geS [0x59]
  | store {args} : Immediate .load8 args → Atom .store8 (0x3c :: args)

inductive Stream : Code → Bytes → Prop where
  | nil : Stream .stop []
  | cons {i k bs xs} : Atom i bs → Stream k xs → Stream (.op i k) (bs ++ xs)
  | block {b k bs xs} : Stream b bs → Stream k xs →
      Stream (.block b k) ([blockByte,emptyByte] ++ bs ++ [endByte] ++ xs)
  | loop {b k bs xs} : Stream b bs → Stream k xs →
      Stream (.loop b k) ([loopByte,emptyByte] ++ bs ++ [endByte] ++ xs)
  | cond {t f k ts fs xs} : Stream t ts → Stream f fs → Stream k xs →
      Stream (.cond t f k) ([ifByte,emptyByte] ++ ts ++ [elseByte] ++ fs ++ [endByte] ++ xs)

inductive FunctionBytes (b : Body) : Bytes → Prop where
  | intro {ls bs} : VectorOf Local b.locals ls → b.locals.length < 2^localBits →
      Stream b.code bs → FunctionBytes b (ls ++ bs ++ [endByte])

inductive Module (m : Image) : Bytes → Prop where
  | intro {h c t} : Header h →
      Section codeId (VectorOf (fun f => Sized (FunctionBytes f)) [m.auxiliary,m.main]) c →
      Section customId Custom t → Module m (h ++ c ++ t)

def fits : Code → Bool
  | .stop => true
  | .op i k => (common i).all fitsAtom && fits k
  | .block b k | .loop b k => fits b && fits k
  | .cond t f k => fits t && fits f && fits k

theorem shared_bytes {i j} (h : common i = some j) :
    Ins.bytes i = Functional.Wasm.instruction j := by
  cases i <;> simp [common] at h <;> subst j <;> rfl

theorem one_atom (i : Ins) (h : (common i).all fitsAtom = true) : Atom i i.bytes := by
  cases eq : common i with
  | some j =>
    rw [eq] at h
    obtain ⟨args,arg,bytes⟩ := atom_bytes j h
    rw [shared_bytes eq,bytes]
    exact .old eq arg
  | none =>
    cases i <;> try contradiction
    · exact .sub
    · exact .div
    · exact .ge
    · exact .le
    · exact .gt
    · exact .unreachable
    · obtain ⟨args,arg,bytes⟩ := atom_bytes .load8 rfl
      have same : [0,0] = args := (List.cons.inj bytes).2
      subst args
      exact .store arg

theorem stream_bytes (c : Code) (h : fits c = true) : Stream c c.bytes := by
  induction c with
  | stop => exact .nil
  | op i k ih =>
    simp only [fits,Bool.and_eq_true] at h
    exact .cons (one_atom i h.1) (ih h.2)
  | block b k ib ik =>
    simp only [fits,Bool.and_eq_true] at h
    exact .block (ib h.1) (ik h.2)
  | loop b k ib ik =>
    simp only [fits,Bool.and_eq_true] at h
    exact .loop (ib h.1) (ik h.2)
  | cond t f k it jf ik =>
    simp only [fits,Bool.and_eq_true] at h
    exact .cond (it h.1.1) (jf h.1.2) (ik h.2)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def bounded (b : Body) :=
  decide (b.locals.length < 16384 ∧ (fnBytes b).length < 16384) && fits b.code

theorem function_bytes (b : Body) (h : bounded b = true) :
    Sized (FunctionBytes b) (sized (fnBytes b)) := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ls,size⟩,ok⟩ := h
  refine .intro (derives_u _ size) ?_
  apply FunctionBytes.intro (ls := vec b.locals (fun k => [1,kindByte k])) (bs := b.code.bytes)
  · apply derives_vec _ _ ls
    intro k _
    cases k <;> exact Local.one (derives_u 1 (by decide))
  · unfold localBits; omega
  · exact stream_bytes _ ok

theorem emitted (m : Image) (h : bounded m.auxiliary = true ∧ bounded m.main = true ∧
    (payload m).length < 16384) : Module m (binary m) := by
  have f := function_bytes _ h.1
  have g := function_bytes _ h.2.1
  have v := Functional.Wasm.Spec.Series.cons (P := fun b => Sized (FunctionBytes b)) f
    (Functional.Wasm.Spec.Series.cons (P := fun b => Sized (FunctionBytes b)) g
      (.nil (P := fun b => Sized (FunctionBytes b))))
  rw [List.append_nil] at v
  exact .intro header_bytes (derives_section codeId h.2.2
    (.intro (xs := [m.auxiliary,m.main]) (derives_u 2 (by decide)) v)) custom_bytes

theorem module_bytes (t : Codec.Tool) : Module (candidate t) (binary (candidate t)) := by
  apply emitted
  cases t <;> decide +kernel

theorem round_trip (t : Codec.Tool) : parse (binary (candidate t)) = some (candidate t) := by
  cases t <;> decide +kernel

end CodecWasm
