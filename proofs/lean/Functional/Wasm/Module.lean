import Functional.Wasm.Grammar

namespace Functional.Wasm.Spec

/-- Blist and Bsection_ have different length fields. The former counts
    values, the latter counts the terminal bytes consumed by its payload.
    An omitted section has no bytes, even for its ID and length. -/
inductive Series (P : α → Bytes → Prop) : List α → Bytes → Prop where
  | nil : Series P [] []
  | cons {x xs b bs} : P x b → Series P xs bs → Series P (x :: xs) (b ++ bs)

inductive VectorOf (P : α → Bytes → Prop) : List α → Bytes → Prop where
  | intro {xs count bs} : BU 32 xs.length count → Series P xs bs →
      VectorOf P xs (count ++ bs)

inductive Sized (P : Bytes → Prop) : Bytes → Prop where
  | intro {bs : Bytes} {size} : BU 32 bs.length size → P bs → Sized P (size ++ bs)

inductive Section (tag : UInt8) (P : Bytes → Prop) : Bytes → Prop where
  | present {bs} : Sized P bs → Section tag P (tag :: bs)

theorem derives_vec {P : α → Bytes → Prop} (xs : List α) (encodeOne : α → Bytes)
    (hl : xs.length < 16384) (h : ∀ x ∈ xs, P x (encodeOne x)) :
    VectorOf P xs (vec xs encodeOne) := by
  apply VectorOf.intro (derives_u _ hl)
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (h x (by simp)) (ih (by simp at hl; omega) fun y hy => h y (by simp [hy]))

theorem singleton {P : α → Bytes → Prop} {x : α} {bs : Bytes} (h : P x bs) :
    VectorOf P [x] (1 :: bs) := by
  have hs := Series.cons h (Series.nil (P := P))
  rw [List.append_nil] at hs
  exact VectorOf.intro (xs := [x]) (derives_u 1 (by decide)) hs

theorem derives_section {P : Bytes → Prop} {bs : Bytes} (tag : UInt8)
    (hl : bs.length < 16384) (h : P bs) : Section tag P (wasmSection tag bs) :=
  .present (.intro (derives_u _ hl) h)

/-- Only the single-byte branch of utf8single is needed. The equation
    between characters and bytes is a premise of the grammar itself. -/
abbrev NameOK (s : String) : Prop :=
  s.toUTF8.data.size < 16384 ∧ s.toList.map Char.toNat = s.toUTF8.data.toList.map UInt8.toNat ∧
  ∀ c ∈ s.toList, c.toNat < singleLimit

def Bname (s : String) (bs : Bytes) : Prop :=
  Sized (fun raw => NameOK s ∧ raw = s.toUTF8.data.toList) bs

theorem derives_name (s : String) (h : NameOK s) : Bname s (name s) :=
  Sized.intro (derives_u _ (by simpa using h.1)) ⟨h,rfl⟩

def typeByte : Kind → UInt8
  | .i32 => i32Byte
  | .i64 => i64Byte

def Bresult (ts : List Kind) : Bytes → Prop :=
  Sized (· = ts.map typeByte)

theorem derives_result (ts : List Kind) (h : ts.length < 16384) :
    Bresult ts (sized (ts.map kindByte)) := by
  apply Sized.intro (derives_u _ (by simpa using h))
  apply List.map_congr_left
  intro t _
  cases t <;> rfl

inductive Btype (t : Signature) : Bytes → Prop where
  | func {a r} : Bresult t.args a → Bresult t.results r → Btype t (functionTypeByte :: (a ++ r))

abbrev Import := String × String × Nat
inductive Bimport : Import → Bytes → Prop where
  | func {mod field x m f b} : Bname mod m → Bname field f → BU 32 x b →
      Bimport (mod,field,x) (m ++ f ++ [functionImportByte] ++ b)

inductive External where
  | func (index : Nat)
  | mem (index : Nat)
  | global (index : Nat)

inductive ExternIdx : External → Bytes → Prop where
  | func {x b} : BU 32 x b → ExternIdx (.func x) (funcExportByte :: b)
  | mem {x b} : BU 32 x b → ExternIdx (.mem x) (memExportByte :: b)
  | global {x b} : BU 32 x b → ExternIdx (.global x) (globalExportByte :: b)

abbrev Export := String × External
inductive Bexport : Export → Bytes → Prop where
  | intro {nm x n b} : Bname nm n → ExternIdx x b → Bexport (nm,x) (n ++ b)

/-- One memory32, one funcref table, one mutable i32 global, one active
    element segment. No start, tag, data, or data-count sections. -/
structure Shape where
  types : List Signature
  imports : List Import
  functionType : Nat
  minimum : Nat
  maximum : Nat
  pages : Nat
  initial : Nat
  exports : List Export
  table : Nat
  offset : Nat
  functions : List Nat

def pilot : Shape :=
  ⟨imports.map Prod.snd ++ [entryType],
    imports.zipIdx.map (fun ((field,_),i) => ("sigil",field,i)),8,1,1,1,1024,
    [("memory",.mem 0),("BUMP_PTR",.global 0),("tool__tool_main",.func 8)],0,0,[8]⟩

inductive Btable : (Nat × Nat) → Bytes → Prop where
  | funcref {lo hi a b} : BU 64 lo a → BU 64 hi b →
      Btable (lo,hi) ([funcRefByte,boundedLimitsByte] ++ a ++ b)

inductive Bmem : Nat → Bytes → Prop where
  | memory32 {lo a} : BU 64 lo a → Bmem lo (openLimitsByte :: a)

inductive Bglobal : Nat → Bytes → Prop where
  | mut32 {v b} : BI 32 v b →
      Bglobal v ([i32Byte,mutableByte,opcode (.const32 v)] ++ b ++ [endByte])

inductive Belem : (Nat × Nat × List Nat) → Bytes → Prop where
  | active {x off ys mode idx offset elems} :
      BU 32 explicitTableMode mode → BU 32 x idx → BI 32 off offset → VectorOf (BU 32) ys elems →
      Belem (x,off,ys) (mode ++ idx ++ [opcode (.const32 off)] ++ offset ++
        [endByte,elementKindByte] ++ elems)

inductive Header (d : Shape) : Bytes → Prop where
  | intro {t i f a m g e l} :
      Section typeId (VectorOf Btype d.types) t →
      Section importId (VectorOf Bimport d.imports) i →
      Section funcId (VectorOf (BU 32) [d.functionType]) f →
      Section tableId (VectorOf Btable [(d.minimum,d.maximum)]) a →
      Section memId (VectorOf Bmem [d.pages]) m →
      Section globalId (VectorOf Bglobal [d.initial]) g →
      Section exportId (VectorOf Bexport d.exports) e →
      Section elemId (VectorOf Belem [(d.table,d.offset,d.functions)]) l →
      Header d ((magicBytes ++ versionBytes) ++ t ++ i ++ f ++ a ++ m ++ g ++ e ++ l)

def typeVector := vec pilot.types fun t =>
  [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)

def importVector := vec pilot.imports fun (mod,field,x) =>
  name mod ++ name field ++ [0] ++ u x

def exportVector := vec pilot.exports fun (nm,x) =>
  name nm ++ match x with
    | .func n => 0 :: u n
    | .mem n => 2 :: u n
    | .global n => 3 :: u n

theorem type_bytes : VectorOf Btype pilot.types typeVector := by
  apply derives_vec _ _ (by decide +kernel)
  intro t ht
  have size : ∀ s ∈ pilot.types, s.args.length < 16384 ∧ s.results.length < 16384 := by
    decide +kernel
  exact Btype.func (derives_result _ (size t ht).1) (derives_result _ (size t ht).2)

theorem import_bytes : VectorOf Bimport pilot.imports importVector := by
  apply derives_vec _ _ (by decide +kernel)
  rintro ⟨m,f,i⟩ h
  have size : ∀ x ∈ pilot.imports, NameOK x.1 ∧ NameOK x.2.1 ∧ x.2.2 < 16384 := by decide +kernel
  obtain ⟨hm,hf,hi⟩ := size _ h
  exact Bimport.func (derives_name _ hm) (derives_name _ hf) (derives_u _ hi)

theorem export_bytes : VectorOf Bexport pilot.exports exportVector := by
  apply derives_vec _ _ (by decide +kernel)
  rintro ⟨nm,x⟩ h
  have size : ∀ e ∈ pilot.exports, NameOK e.1 ∧
      (match e.2 with | .func i | .mem i | .global i => i) < 16384 := by decide +kernel
  obtain ⟨hn,hi⟩ := size _ h
  apply Bexport.intro (derives_name nm hn)
  cases x with
  | func i => exact .func (derives_u i hi)
  | mem i => exact .mem (derives_u i hi)
  | global i => exact .global (derives_u i hi)

set_option maxRecDepth 4096 in
theorem header_bytes : Header pilot declarations := by
  have one : BU 64 1 [1] := small_unsigned (n := 1) (by decide) (by decide)
  have eight : BU 32 8 [8] := derives_u 8 (by decide)
  have glob : BI 32 1024 [128,8] := derives_signed 5 32 1024 (by decide)
  have seg : Belem (0,0,[8]) [2,0,65,0,11,0,1,8] :=
    .active (derives_u 2 (by decide)) (derives_u 0 (by decide))
      (derives_signed 5 32 0 (by decide)) (singleton eight)
  exact Header.intro
    (derives_section typeId (bs := typeVector) (by decide +kernel) type_bytes)
    (derives_section importId (bs := importVector) (by decide +kernel) import_bytes)
    (derives_section funcId (bs := [1,8]) (by decide) (singleton eight))
    (derives_section tableId (bs := [1,112,1,1,1]) (by decide) (singleton (.funcref one one)))
    (derives_section memId (bs := [1,0,1]) (by decide) (singleton (.memory32 one)))
    (derives_section globalId (bs := [1,127,1,65,128,8,11]) (by decide) (singleton (.mut32 glob)))
    (derives_section exportId (bs := exportVector) (by decide +kernel) export_bytes)
    (derives_section elemId (bs := [1,2,0,65,0,11,0,1,8]) (by decide) (singleton seg))


/-- Restrict Blocals to groups of one. Concatenation then yields exactly
    the declared local list, in order. -/
inductive Local : Kind → Bytes → Prop where
  | one {t n} : BU 32 1 n → Local t (n ++ [typeByte t])

inductive Func (b : Body) : Bytes → Prop where
  | intro {ls bs} : VectorOf Local b.locals ls → b.locals.length < 2^localBits →
      Stream b.code bs → Func b (ls ++ bs ++ [endByte])

inductive Custom : Bytes → Prop where
  | intro {s nm} (data : Bytes) : Bname s nm → Custom (nm ++ data)

/-- The data projection of free indices. The function type and numeric
    locals contribute none. Blocks shift labels and functions bind locals,
    neither of which changes the data projection. -/
def NoData : Code → Prop
  | .stop => True
  | .op i k => IndexSpace.data ∉ spaces i ∧ NoData k
  | .block b k | .loop b k => NoData b ∧ NoData k
  | .cond t f k => NoData t ∧ NoData f ∧ NoData k

theorem no_data (c : Code) : NoData c := by
  induction c with
  | stop => trivial
  | op i _ ih => exact ⟨by cases i <;> simp [spaces], ih⟩
  | block _ _ a b | loop _ _ a b => exact ⟨a,b⟩
  | cond _ _ _ a b c => exact ⟨a,b,c⟩

/-- Bmodule with a single function index and a single code body, no data
    indices and just one trailing custom section (discarded by the spec).
    Host-profile equality is a separate, stronger SIGIL requirement. -/
inductive Module (d : Shape) (b : Body) : Bytes → Prop where
  | intro {h c t} :
      sectionOrder = [typeId,importId,funcId,tableId,memId,tagId,globalId,exportId,
        startId,elemId,datacntId,codeId,dataId] →
      NoData b.code → Header d h → Section codeId (VectorOf (fun f => Sized (Func f)) [b]) c →
      Section customId Custom t → Module d b (h ++ c ++ t)

def localVector (b : Body) := vec b.locals (fun t => [1, kindByte t])
def bodyBytes (b : Body) := localVector b ++ instructions b.code ++ [11]

theorem body_bytes (s : Subject) : Func (body s) (bodyBytes (body s)) := by
  have hl : (body s).locals.length < 16384 := by
    cases s with
    | echo => decide
    | line l => cases l <;> decide
  apply Func.intro (ls := localVector (body s)) (bs := instructions (body s).code)
  · apply derives_vec _ _ hl
    intro k _
    cases k <;> exact Local.one (derives_u 1 (by decide))
  · unfold localBits; omega
  · apply derives_stream
    cases s with
    | echo => rfl
    | line l => cases l <;> rfl

theorem custom_bytes : Section customId Custom profile := by
  unfold profile
  apply derives_section _ (by decide +kernel)
  rw [List.append_assoc]
  exact Custom.intro _ (derives_name "sigil.host-profile" (by decide +kernel))

set_option maxRecDepth 4096 in
theorem module_bytes (s : Subject) : Module pilot (body s) (binary (body s)) := by
  have sizes : (bodyBytes (body s)).length < 16384 ∧
      (1 :: sized (bodyBytes (body s))).length < 16384 := by
    cases s with
    | echo => decide +kernel
    | line l => cases l <;> decide +kernel
  have fn : Sized (Func (body s)) (sized (bodyBytes (body s))) :=
    .intro (derives_u _ sizes.1) (body_bytes s)
  exact Module.intro rfl (no_data _) header_bytes
    (derives_section codeId sizes.2 (singleton (P := fun b => Sized (Func b)) fn)) custom_bytes

theorem accepted_module {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true) :
    Module pilot (body s) inner.data.toList ∧ selection.data.toList = entry ∧
    outer.size = 0 ∧ (∃ before, inner.data.toList = before ++ profile) := by
  obtain ⟨_,he,ho,_,hi,_⟩ := checked h
  rw [← hi]
  exact ⟨module_bytes s,he,ho,_,rfl⟩

end Functional.Wasm.Spec
