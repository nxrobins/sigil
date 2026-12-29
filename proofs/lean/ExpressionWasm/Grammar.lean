import ExpressionWasm.Layouts

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Functional.Wasm (Kind Bytes sized kindByte vec)
open Functional.Wasm.Spec (blockByte loopByte ifByte elseByte endByte emptyByte Section
  customId Custom Header codeId VectorOf Local Sized pilot derives_vec derives_section
  derives_u singleton header_bytes custom_bytes localBits)

-- The added no-immediate productions are separate from both the
-- byte emitter and the evaluator.
inductive Atom : Ins → Bytes → Prop where
  | old {i xs} : BufferWasm.Atom i xs → Atom (.basic i) xs
  | dead : Atom .unreachable [0x00]
  | eq : Atom (.numeric .eq) [0x51]
  | gt : Atom (.numeric .gtS) [0x55]
  | band : Atom (.numeric .and) [0x83]
  | bor : Atom (.numeric .or) [0x84]
  | shift : Atom (.numeric .shrS) [0x87]
  | div : Atom (.numeric .divS) [0x7f]
  | rem : Atom (.numeric .remS) [0x81]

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

inductive Module (b : Body) : Bytes → Prop where
  | intro {h c t} : Header pilot h →
      Section codeId (VectorOf (fun f => Sized (FunctionBytes f)) [b]) c →
      Section customId Custom t → Module b (h ++ c ++ t)

def fitsIns : Ins → Bool
  | .basic i => (BufferWasm.common i).all Functional.Wasm.Spec.fitsAtom
  | _ => true

def fits : Code → Bool
  | .stop => true
  | .op i k => fitsIns i && fits k
  | .block b k | .loop b k => fits b && fits k
  | .cond t f k => fits t && fits f && fits k

theorem one_atom (i : Ins) (h : fitsIns i = true) : Atom i i.bytes := by
  cases i with
  | basic i => exact .old (BufferWasm.one_atom i h)
  | unreachable => exact .dead
  | numeric o => cases o <;> constructor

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

def fnBytes (b : Body) : Bytes := vec b.locals (fun k => [1,kindByte k]) ++ b.code.bytes ++ [11]

theorem module_bytes (t : Guest) : Module (body t) (binary (body t)) := by
  have sizes : (body t).locals.length < 16384 ∧ (fnBytes (body t)).length < 16384 ∧
      (1 :: sized (fnBytes (body t))).length < 16384 ∧ fits (body t).code = true := by
    cases t <;> decide +kernel
  have fn : FunctionBytes (body t) (fnBytes (body t)) := by
    apply FunctionBytes.intro (ls := vec (body t).locals (fun k => [1,kindByte k]))
      (bs := (body t).code.bytes)
    · apply derives_vec _ _ sizes.1
      intro k _
      cases k <;> exact Local.one (derives_u 1 (by decide))
    · unfold localBits; omega
    · exact stream_bytes _ sizes.2.2.2
  have enc : Sized (FunctionBytes (body t)) (sized (fnBytes (body t))) :=
    .intro (derives_u _ sizes.2.1) fn
  exact .intro header_bytes
    (derives_section codeId sizes.2.2.1 (singleton (P := fun b => Sized (FunctionBytes b)) enc))
    custom_bytes


end ExpressionWasm
