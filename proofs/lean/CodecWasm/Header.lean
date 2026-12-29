import CodecWasm.Binary
import Functional.Wasm.Typing

namespace CodecWasm
open Functional.Wasm (Bytes Kind Signature imports entryType vec sized name kindByte u)
open Functional.Wasm.Spec

def types := imports.map Prod.snd ++ [helperType,entryType]
def exports : List Export :=
  [("memory",.mem 0),("BUMP_PTR",.global 0),("tool__tool_main",.func 9)]

inductive Header : Bytes → Prop where
  | intro {t i f a m g e l} :
      Section typeId (VectorOf Btype types) t →
      Section importId (VectorOf Bimport pilot.imports) i →
      Section funcId (VectorOf (BU 32) [8,9]) f →
      Section tableId (VectorOf Btable [(2,2)]) a →
      Section memId (VectorOf Bmem [1]) m →
      Section globalId (VectorOf Bglobal [1024]) g →
      Section exportId (VectorOf Bexport exports) e →
      Section elemId (VectorOf Belem [(0,0,[8,9])]) l →
      Header ((magicBytes ++ versionBytes) ++ t ++ i ++ f ++ a ++ m ++ g ++ e ++ l)

def typeVector := vec types fun t =>
  [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)

def exportVector := vec exports fun (nm,x) =>
  name nm ++ match x with
    | .func n => 0 :: u n
    | .mem n => 2 :: u n
    | .global n => 3 :: u n

theorem type_bytes : VectorOf Btype types typeVector := by
  apply derives_vec _ _ (by decide +kernel)
  intro t ht
  have size : ∀ s ∈ types, s.args.length < 16384 ∧ s.results.length < 16384 := by
    decide +kernel
  exact Btype.func (derives_result _ (size t ht).1) (derives_result _ (size t ht).2)

theorem export_bytes : VectorOf Bexport exports exportVector := by
  apply derives_vec _ _ (by decide +kernel)
  rintro ⟨nm,x⟩ h
  have size : ∀ e ∈ exports, NameOK e.1 ∧
      (match e.2 with | .func i | .mem i | .global i => i) < 16384 := by decide +kernel
  obtain ⟨hn,hi⟩ := size _ h
  apply Bexport.intro (derives_name nm hn)
  cases x with
  | func i => exact .func (derives_u i hi)
  | mem i => exact .mem (derives_u i hi)
  | global i => exact .global (derives_u i hi)

set_option maxRecDepth 4096 in
theorem header_bytes : Header declarations := by
  have one : BU 64 1 [1] := small_unsigned (n := 1) (by decide) (by decide)
  have eight : BU 32 8 [8] := derives_u 8 (by decide)
  have nine : BU 32 9 [9] := derives_u 9 (by decide)
  have pair : VectorOf (BU 32) [8,9] [2,8,9] :=
    .intro (xs := [8,9]) (derives_u 2 (by decide)) (.cons eight (.cons nine .nil))
  have two : BU 64 2 [2] := small_unsigned (n := 2) (by decide) (by decide)
  have glob : BI 32 1024 [128,8] := derives_signed 5 32 1024 (by decide)
  have seg : Belem (0,0,[8,9]) [2,0,65,0,11,0,2,8,9] :=
    .active (derives_u 2 (by decide)) (derives_u 0 (by decide))
      (derives_signed 5 32 0 (by decide)) pair
  exact Header.intro
    (derives_section typeId (bs := typeVector) (by decide +kernel) type_bytes)
    (derives_section importId (bs := importVector) (by decide +kernel) import_bytes)
    (derives_section funcId (bs := [2,8,9]) (by decide) pair)
    (derives_section tableId (bs := [1,112,1,2,2]) (by decide) (singleton (.funcref two two)))
    (derives_section memId (bs := [1,0,1]) (by decide) (singleton (.memory32 one)))
    (derives_section globalId (bs := [1,127,1,65,128,8,11]) (by decide) (singleton (.mut32 glob)))
    (derives_section exportId (bs := exportVector) (by decide +kernel) export_bytes)
    (derives_section elemId (bs := [1,2,0,65,0,11,0,2,8,9]) (by decide) (singleton seg))


end CodecWasm
