import ResultWasm.Binary
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Functional.Wasm (vec kindByte sized)
open Functional.Wasm.Spec

-- One grammar for both declarations. The IR indexes defined functions from
-- zero. The Wasm table and function type indices include the import prefix.
inductive Prelude (o : Order) : Bytes → Prop where
  | intro {t i f a m g e l} :
      Section typeId (VectorOf Btype (signatures o)) t →
      Section importId (VectorOf Bimport pilot.imports) i →
      Section funcId (VectorOf (BU 32) [8,9,10,11,12]) f →
      Section tableId (VectorOf Btable [(5,5)]) a →
      Section memId (VectorOf Bmem [1]) m →
      Section globalId (VectorOf Bglobal [1024]) g →
      Section exportId (VectorOf Bexport (exports o)) e →
      Section elemId (VectorOf Belem [(0,0,[8,9,10,11,12])]) l →
      Prelude o ((magicBytes ++ versionBytes) ++ t ++ i ++ f ++ a ++ m ++ g ++ e ++ l)

theorem signature_bytes (o) : VectorOf Btype (signatures o) (typeVector o) := by
  apply derives_vec _ _ (by cases o <;> decide +kernel)
  intro t ht
  have size : ∀ s ∈ signatures o, s.args.length < 16384 ∧ s.results.length < 16384 := by
    cases o <;> decide +kernel
  exact Btype.func (derives_result _ (size t ht).1) (derives_result _ (size t ht).2)

theorem exports_bytes (o) : VectorOf Bexport (exports o) (exportVector o) := by
  apply derives_vec _ _ (by cases o <;> decide +kernel)
  rintro ⟨nm,x⟩ h
  have size : ∀ e ∈ exports o, NameOK e.1 ∧
      (match e.2 with | .func i | .mem i | .global i => i) < 16384 := by
    cases o <;> decide +kernel
  obtain ⟨hn,hi⟩ := size _ h
  apply Bexport.intro (derives_name nm hn)
  cases x with
  | func i => exact .func (derives_u i hi)
  | mem i => exact .mem (derives_u i hi)
  | global i => exact .global (derives_u i hi)

theorem prelude_bytes (o) : Prelude o (header o) := by
  have one : BU 64 1 [1] := small_unsigned (n := 1) (by decide) (by decide)
  have five : BU 64 5 [5] := small_unsigned (n := 5) (by decide) (by decide)
  have ids : VectorOf (BU 32) [8,9,10,11,12] [5,8,9,10,11,12] :=
    .intro (xs := [8,9,10,11,12]) (derives_u 5 (by decide))
      (.cons (derives_u 8 (by decide)) (.cons (derives_u 9 (by decide))
        (.cons (derives_u 10 (by decide)) (.cons (derives_u 11 (by decide))
          (.cons (derives_u 12 (by decide)) .nil)))))
  have glob : BI 32 1024 [128,8] := derives_signed 5 32 1024 (by decide)
  have seg : Belem (0,0,[8,9,10,11,12]) [2,0,65,0,11,0,5,8,9,10,11,12] :=
    .active (derives_u 2 (by decide)) (derives_u 0 (by decide))
      (derives_signed 5 32 0 (by decide)) ids
  exact .intro
    (derives_section typeId (bs := typeVector o) (by cases o <;> decide +kernel) (signature_bytes o))
    (derives_section importId (bs := importVector) (by decide +kernel) import_bytes)
    (derives_section funcId (bs := [5,8,9,10,11,12]) (by decide) ids)
    (derives_section tableId (bs := [1,112,1,5,5]) (by decide) (singleton (.funcref five five)))
    (derives_section memId (bs := [1,0,1]) (by decide) (singleton (.memory32 one)))
    (derives_section globalId (bs := [1,127,1,65,128,8,11]) (by decide) (singleton (.mut32 glob)))
    (derives_section exportId (bs := exportVector o) (by cases o <;> decide +kernel) (exports_bytes o))
    (derives_section elemId (bs := [1,2,0,65,0,11,0,5,8,9,10,11,12]) (by decide) (singleton seg))

def Memarg (align off : Nat) (bs : Bytes) : Prop :=
  ∃ a b, BU 32 align a ∧ BU 64 off b ∧ align < 2^implicitMemoryBits ∧ bs = a ++ b

def Arg : Atom → Bytes → Prop
  | .get x,b | .set x,b | .call x,b => BU 32 x b
  | .i32 n,b => BI 32 n b
  | .i64 n,b => BI 64 n b
  | .exitBlock,b => BU 32 0 b
  | .read,b | .write,b => Memarg 0 0 b
  | .tag,b | .putTag,b => Memarg 2 0 b
  | .field false,b => Memarg 2 4 b
  | .field true,b | .putField,b => Memarg 3 4 b
  | _,b => b = []

def fits : Atom → Bool
  | .get x | .set x | .call x => decide (x < 16384)
  | .i32 n => fitsSigned 5 32 n
  | .i64 n => fitsSigned 5 64 n
  | _ => true

theorem arg_bytes (i : Atom) (h : fits i = true) : Arg i (immediate i) := by
  have mem (x y : Nat) (a : x < 4) (b : y ≤ 4) : Memarg x y [x.toUInt8,y.toUInt8] :=
    ⟨_,_,derives_u x (by omega),small_unsigned (n := y) (by omega) (by omega),
      by unfold implicitMemoryBits; omega,by simp [Functional.Wasm.u,show x < 128 by omega]⟩
  cases i
  case field a =>
    cases a
    · exact mem 2 4 (by decide) (by decide)
    · exact mem 3 4 (by decide) (by decide)
  all_goals first
    | rfl
    | exact derives_u _ (of_decide_eq_true h)
    | exact derives_signed 5 _ _ h
    | exact derives_u 0 (by decide)
    | exact mem 0 0 (by decide) (by decide)
    | exact mem 2 0 (by decide) (by decide)
    | exact mem 3 4 (by decide) (by decide)

inductive Stream : Script → Bytes → Prop where
  | nil : Stream .done []
  | cons {i k bs xs} : Arg i bs → Stream k xs → Stream (.step i k) (opcode i :: (bs ++ xs))
  | block {b k bs xs} : Stream b bs → Stream k xs →
      Stream (.block b k) ([blockByte,emptyByte] ++ bs ++ [endByte] ++ xs)
  | cond {t f k ts fs xs} : Stream t ts → Stream f fs → Stream k xs →
      Stream (.branch t f k) ([ifByte,emptyByte] ++ ts ++ [elseByte] ++ fs ++ [endByte] ++ xs)
  | single {t k ts xs} : Stream t ts → Stream k xs →
      Stream (.whenTrue t k) ([ifByte,emptyByte] ++ ts ++ [endByte] ++ xs)

def bounded : Script → Bool
  | .done => true
  | .step i k => fits i && bounded k
  | .block t k | .whenTrue t k => bounded t && bounded k
  | .branch t f k => bounded t && bounded f && bounded k

theorem stream_bytes (s) (h : bounded s = true) : Stream s (instructions s) := by
  induction s with
  | done => exact .nil
  | step i k ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (arg_bytes i a) (ih b)
  | block _ _ a b => exact .block (a (Bool.and_eq_true_iff.mp h).1) (b (Bool.and_eq_true_iff.mp h).2)
  | whenTrue _ _ a b => exact .single (a (Bool.and_eq_true_iff.mp h).1) (b (Bool.and_eq_true_iff.mp h).2)
  | branch _ _ _ a b c =>
    obtain ⟨ab,z⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ab
    exact .cond (a x) (b y) (c z)

inductive FunctionBytes (f : Fn) : Bytes → Prop where
  | intro {ls bs} : VectorOf Local f.locals ls → f.locals.length < 2^localBits →
      Stream f.code bs → FunctionBytes f (ls ++ bs ++ [endByte])

inductive Encoded (o : Order) (fs : List Fn) : Bytes → Prop where
  | intro {h c t} : Prelude o h →
      Section codeId (VectorOf (fun f => Sized (FunctionBytes f)) fs) c →
      Section customId Custom t → Encoded o fs (h ++ c ++ t)

theorem grammar (o v) : Encoded o (bodies o v) (encode o v) := by
  have small : ∀ f ∈ bodies o v, f.locals.length < 16384 ∧ bounded f.code = true ∧
      (fnBytes f).length < 16384 := by cases o <;> cases v <;> decide +kernel
  refine .intro (prelude_bytes o) (derives_section codeId (bs := payload (bodies o v))
    (by cases o <;> cases v <;> decide +kernel) ?_) custom_bytes
  apply derives_vec _ _ (by cases o <;> cases v <;> decide +kernel)
  intro f hf
  obtain ⟨hl,hb,hs⟩ := small f hf
  apply Sized.intro (derives_u _ hs)
  apply FunctionBytes.intro (ls := vec f.locals (fun t => [1,kindByte t])) (bs := instructions f.code)
  · apply derives_vec _ _ hl
    intro k _
    cases k <;> exact Local.one (derives_u 1 (by decide))
  · unfold localBits; omega
  · exact stream_bytes _ hb

end ResultWasm
