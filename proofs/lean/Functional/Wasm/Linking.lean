import Functional.Wasm.Validation

/- Specialization of Module_ok to Shape. A type section entry is one
   final FUNC with numeric parameters and results and no supertypes.
   A function index, a type index and a selector within a recursive
   group are different quantities even if their numeric values agree. -/
namespace Functional.Wasm.Spec.Linking

structure Definition where
  group : List Signature
  slot : Nat

/-- A substitution traverses the arguments and results. Each leaf is
    a number type. There are no variables to replace under any binder. -/
def substitute (t : Signature) : Signature :=
  ⟨t.args.map id,t.results.map id⟩

def close (dt : Definition) : Definition :=
  ⟨dt.group.map substitute,dt.slot⟩

def roll (t : Signature) : Definition := ⟨[substitute t],0⟩
def expand (dt : Definition) : Option Signature := (dt.group.map substitute)[dt.slot]?

theorem numeric_closed (t : Signature) : substitute t = t := by simp [substitute]

theorem close_eq (dt : Definition) : close dt = dt := by
  have h : substitute = id := funext numeric_closed
  simp [close,h]

theorem expand_roll (t : Signature) : expand (roll t) = some t := by
  simp [expand,roll,numeric_closed]

/-- Rectype_ok and Rectype_ok2 have no parent constraints for these
    singleton groups. The selector must still be in range. -/
structure EntryOK (dt : Definition) (t : Signature) : Prop where
  singleton : dt.group = [t]
  selector : dt.slot < dt.group.length
  expanded : expand dt = some t
  closed : close dt = dt

theorem roll_ok (t : Signature) : EntryOK (roll t) t :=
  ⟨by simp [roll,numeric_closed],Nat.zero_lt_succ _,expand_roll t,close_eq _⟩

/-- Types_ok appends one definition per group in source order. -/
inductive GroupsOK : List Signature → List Definition → Prop where
  | nil : GroupsOK [] []
  | cons {t dt ts ds} : EntryOK dt t → GroupsOK ts ds → GroupsOK (t::ts) (dt::ds)

theorem groups_ok (ts : List Signature) : GroupsOK ts (ts.map roll) := by
  induction ts with
  | nil => exact .nil
  | cons t _ ih => exact .cons (roll_ok t) ih

/-- Project the import list to functions. Each external function type
    references a group by index. Check expansion and take its closure
    before adding the type to the function-index space. -/
inductive Imported (types : List Signature) : List Import → List Definition → Prop where
  | nil : Imported types [] []
  | cons {m f i is ds t dt} : (types.map roll)[i]? = some dt → EntryOK dt t →
      Imported types is ds → Imported types ((m,f,i)::is) (close dt::ds)

theorem imports_exist {types : List Signature} {is : List Import}
    (h : ∀ i ∈ is, i.2.2 < types.length) : ∃ ds, Imported types is ds := by
  induction is with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    rcases x with ⟨m,f,i⟩
    obtain ⟨ds,tail⟩ := ih fun y hy => h y (by simp [hy])
    have hi : i < types.length := h (m,f,i) (by simp)
    have eq := List.getElem?_eq_getElem hi
    exact ⟨_,.cons (dt := roll types[i]) (by simp [List.getElem?_map,eq]) (roll_ok _) tail⟩

theorem import_length {ts is ds} (p : Imported ts is ds) : ds.length = is.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Extending the closed imported definitions with the fresh function
    agrees pointwise with indexing the declaration then expanding its
    type. This includes invalid indices and duplicate signatures. -/
theorem selection {ts is ds} (p : Imported ts is ds) {i t}
    (h : ts[i]? = some t) (x : Nat) :
    (ds ++ [roll t])[x]? = (((is.map (·.2.2) ++ [i])[x]?).bind
      (fun j => ts[j]?)).map roll := by
  induction p generalizing x with
  | nil =>
    cases x with
    | zero => simp [h]
    | succ n => simp
  | cons head _ _ ih =>
    cases x with
    | zero => simpa [close_eq,List.getElem?_map] using head.symm
    | succ n => exact ih n

/-- Each constructor records the whole projected type. memory32 has
    no maximum. table32 holds nullable function references. The global
    is mutable i32. The segment type is non-null REF FUNC. -/
inductive Cell where
  | typeDef (dt : Definition)
  | function (dt : Definition)
  | declared (x : Nat)
  | memory32 (pages : Nat)
  | table32 (lo hi : Nat)
  | global32
  | segment

abbrev Env := Space → List Cell

def exportedIndex : Export → Option Nat
  | (_, .func x) => some x
  | _ => none

/-- FUNCS in the auxiliary module with the functions and start removed.
    The global, table default and offset are closed constants. -/
def declared (d : Shape) : List Nat :=
  refOrder.flatMap fun
    | .elements => d.functions
    | .exports => d.exports.filterMap exportedIndex

theorem declared_eq (d : Shape) :
    declared d = d.functions ++ d.exports.filterMap exportedIndex := by
  simp [declared,refOrder]

def supply (d : Shape) (ds : List Definition) : Source → List Cell
  | .types => d.types.map (Cell.typeDef ∘ roll)
  | .importFuncs => ds.map Cell.function
  | .funcs => [.function (roll entryType)]
  | .refs => (declared d).map Cell.declared
  | .globals => [.global32]
  | .mems => [.memory32 d.pages]
  | .tables => [.table32 d.minimum d.maximum]
  | .elems => [.segment]
  | .importGlobals | .importMems | .importTables | .importTags | .tags | .datas => []

/-- C' and C in Module_ok. Field order, phase selection and concatenation
    order within each field are extracted from the pinned rule. -/
def contextAt (d : Shape) (ds : List Definition) (site : Site) : Env := fun space =>
  let initial := (prior space).flatMap (supply d ds)
  match stage site with
  | .prior => initial
  | .full => initial ++ (added space).flatMap (supply d ds)

def functions (ds : List Definition) := ds ++ [roll entryType]

def early (d : Shape) (ds : List Definition) : Env
  | .types => d.types.map (Cell.typeDef ∘ roll)
  | .funcs => (functions ds).map Cell.function
  | .refs => (declared d).map Cell.declared
  | _ => []

def complete (d : Shape) (ds : List Definition) : Env
  | .globals => [.global32]
  | .mems => [.memory32 d.pages]
  | .tables => [.table32 d.minimum d.maximum]
  | .elems => [.segment]
  | other => early d ds other

theorem phases (d : Shape) (ds : List Definition) (site : Site) :
    contextAt d ds site = match site with
      | .tag | .globals | .memory | .table => early d ds
      | .function | .data | .element | .start | .exported => complete d ds := by
  funext field
  cases site <;> cases field <;>
    simp [contextAt,stage,prior,added,early,complete,supply,functions]

structure Bound (d : Shape) (ds : List Definition) : Prop where
  imported : Imported d.types d.imports ds
  definition : d.types[d.functionType]? = some entryType

theorem all_functions {d ds} (p : Bound d ds) (x : Nat) :
    (functions ds)[x]? = (functionAt d x).map roll :=
  selection p.imported p.definition x

theorem in_range {d ds} (p : Bound d ds) {x : Nat} (h : x < d.imports.length + 1) :
    ∃ dt t, (functions ds)[x]? = some dt ∧ EntryOK dt t := by
  have hx : x < (functions ds).length := by
    simpa [functions,import_length p.imported] using h
  have eq := (all_functions p x).symm.trans (List.getElem?_eq_getElem hx)
  cases hs : functionAt d x with
  | none => simp [hs] at eq
  | some t => exact ⟨_,t,by rw [all_functions p,hs]; rfl,roll_ok t⟩

theorem body_lookup {d ds} (p : Bound d ds) (x : Nat) :
    (contextAt d ds .function .funcs)[x]? =
      (functionAt d x).map (Cell.function ∘ roll) := by
  rw [phases]
  change ((functions ds).map Cell.function)[x]? = _
  rw [List.getElem?_map,all_functions p,Option.map_map]


inductive Heap where
  | func
  | specific (dt : Definition)

inductive HeapSub : Heap → Heap → Prop where
  | refl {h} : HeapSub h h
  | func {dt t} : expand dt = some t → HeapSub (.specific dt) .func

inductive Ty where
  | i32
  | ref (nullable : Bool) (heap : Heap)

/-- Value subtyping for a single constant result. The input stack and
    both lists of local writes are empty, so instruction subtyping
    requires just this covariant result judgment. -/
inductive Sub : Ty → Ty → Prop where
  | num : Sub .i32 .i32
  | nonnull {a b} : HeapSub a b → Sub (.ref false a) (.ref false b)
  | nullable {a b n} : HeapSub a b → Sub (.ref n a) (.ref true b)

inductive Literal where
  | number (n : Nat)
  | nullFunc
  | function (index : Nat)

/-- Only CONST, REF.NULL and REF.FUNC are used by these constant
    expressions. In particular, a valid function index alone is
    insufficient to type REF.FUNC. -/
inductive Constant (c : Env) : Literal → Ty → Prop where
  | number {n} : n < 2^32 → Constant c (.number n) .i32
  | nullFunc : Constant c .nullFunc (.ref true .func)
  | function {x dt} : (c refFuncs)[x]? = some (.function dt) →
      Cell.declared x ∈ c refMembers →
      Constant c (.function x) (.ref refNullable (.specific dt))

def ConstExpr (c : Env) (lit : Literal) (t : Ty) : Prop :=
  ∃ actual, Constant c lit actual ∧ Sub actual t

theorem element_expr {d ds} (p : Bound d ds) {x : Nat}
    (hx : x ∈ d.functions) (valid : x < d.imports.length + 1) :
    ConstExpr (contextAt d ds .element) (.function x) (.ref false .func) := by
  obtain ⟨dt,t,index,ok⟩ := in_range p valid
  rw [phases]
  refine ⟨_,.function (dt := dt) ?_ ?_,.nonnull (.func ok.expanded)⟩
  · change ((functions ds).map Cell.function)[x]? = _
    simp [List.getElem?_map,index]
  · change Cell.declared x ∈ (declared d).map Cell.declared
    exact List.mem_map_of_mem (by rw [declared_eq]; exact List.mem_append_left _ hx)

structure Active (d : Shape) (c : Env) : Prop where
  members : ∀ x ∈ d.functions, ConstExpr c (.function x) (.ref false .func)
  target : (c targetTables)[d.table]? = some (.table32 d.minimum d.maximum)
  compatible : Sub (.ref false .func) (.ref true .func)
  offset : ConstExpr c (.number d.offset) .i32

theorem active_ok {d ds} (p : Bound d ds) (h : DeclarationsOK d) :
    Active d (contextAt d ds .element) := by
  refine ⟨fun x hx => element_expr p hx (h.refs x hx),?_,.nullable .refl,
    ⟨_,.number h.active.2,.num⟩⟩
  rw [h.active.1,phases]
  rfl

/-- Externtypes after closure. The memory has no maximum and the
    mutable global is a number, so substitution only traverses FUNC. -/
inductive Extern where
  | func (dt : Definition)
  | mem (pages : Nat)
  | global

def closeExtern : Extern → Extern
  | .func dt => .func (close dt)
  | x => x

theorem extern_closed (x : Extern) : closeExtern x = x := by
  cases x <;> simp [closeExtern,close_eq]

inductive Lookup (c : Env) : External → Extern → Prop where
  | func {i dt} : (c funcExports)[i]? = some (.function dt) →
      Lookup c (.func i) (.func dt)
  | mem {i n} : (c memExports)[i]? = some (.memory32 n) →
      Lookup c (.mem i) (.mem n)
  | global {i} : (c globalExports)[i]? = some .global32 →
      Lookup c (.global i) .global

theorem lookup_ok {d ds} (p : Bound d ds) {index} (h : ExportOK d index) :
    ∃ t, Lookup (contextAt d ds .exported) index t := by
  rw [phases]
  cases index with
  | func x =>
    obtain ⟨dt,_,hit,_⟩ := in_range p h
    refine ⟨_,.func (dt := dt) ?_⟩
    change ((functions ds).map Cell.function)[x]? = _
    simp [List.getElem?_map,hit]
  | mem x =>
    have : x = 0 := h
    subst x
    exact ⟨_,.mem (n := d.pages) rfl⟩
  | global x =>
    have : x = 0 := h
    subst x
    exact ⟨_,.global rfl⟩


inductive Exported (c : Env) : List Export → List (String × Extern) → Prop where
  | nil : Exported c [] []
  | cons {name i t es ts} : Lookup c i t → Exported c es ts →
      Exported c ((name,i)::es) ((name,t)::ts)

theorem exports_exist {d ds} (p : Bound d ds) {es : List Export}
    (h : ∀ e ∈ es, ExportOK d e.2) :
    ∃ ts, Exported (contextAt d ds .exported) es ts := by
  induction es with
  | nil => exact ⟨[],.nil⟩
  | cons e es ih =>
    obtain ⟨ts,tail⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨t,hit⟩ := lookup_ok p (h e (by simp))
    exact ⟨_,.cons hit tail⟩

/-- The external types in order, retaining the associated export names
    for the separate embedding check. The spec projects out those names. -/
structure Interface where
  inputs : List Extern
  outputs : List (String × Extern)

def closure (a : Interface) : Interface :=
  ⟨a.inputs.map closeExtern,a.outputs.map (fun (name,t) => (name,closeExtern t))⟩

theorem closure_eq (a : Interface) : closure a = a := by
  have h : closeExtern = id := funext extern_closed
  simp [closure,h]

def externalTypes (ds : List Definition) (ts : List (String × Extern)) : Interface :=
  closure ⟨ds.map Extern.func,ts⟩

/-- Module_ok under the syntactic restrictions of Shape. There are no
    tags, data or start. The sole global has no earlier defined global.
    All references from the function body use the same context as the
    declarations, including the function's own index. -/
structure Checked (d : Shape) (b : Body) (ds : List Definition)
    (ts : List (String × Extern)) : Prop where
  types : GroupsOK d.types (d.types.map roll)
  bindings : Bound d ds
  phases : ∀ s, contextAt d ds s = match s with
    | .tag | .globals | .memory | .table => early d ds
    | .function | .data | .element | .start | .exported => complete d ds
  globalInit : ConstExpr (contextAt d ds .globals) (.number d.initial) .i32
  tableInit : ConstExpr (contextAt d ds .table) .nullFunc (.ref true .func)
  elements : Active d (contextAt d ds .element)
  function : Validation.Validated d b
  expanded : (contextAt d ds .function .types)[d.functionType]? = some (.typeDef (roll entryType))
  codeIndices : ∀ x, (contextAt d ds .function .funcs)[x]? =
    (functionAt d x).map (Cell.function ∘ roll)
  memory : (contextAt d ds .function .mems)[0]? = some (.memory32 d.pages)
  exports : Exported (contextAt d ds .exported) d.exports ts
  disjoint : (d.exports.map Prod.fst).Nodup

def Judged (d : Shape) (b : Body) (m : Interface) : Prop :=
  ∃ ds ts, Checked d b ds ts ∧ externalTypes ds ts = m

theorem reconstruct {d b} (h : ModuleOK d b) : ∃ m, Judged d b m := by
  obtain ⟨ds,hds⟩ := imports_exist h.declarations.imports
  have p : Bound d ds := ⟨hds,h.declarations.function⟩
  obtain ⟨ts,hts⟩ := exports_exist p h.declarations.defined
  refine ⟨_,ds,ts,?_,rfl⟩
  refine ⟨groups_ok _,p,phases d ds,
    ⟨_,.number h.declarations.global,.num⟩,⟨_,.nullFunc,.nullable .refl⟩,
    active_ok p h.declarations,Validation.validate_function h,?_,body_lookup p,?_,
    hts,h.declarations.distinct⟩
  · rw [phases]
    change (d.types.map (Cell.typeDef ∘ roll))[d.functionType]? = _
    simp [List.getElem?_map,h.declarations.function]
  · rw [phases]
    rfl

theorem imports_unique {types is ds es}
    (h : Imported types is ds) (k : Imported types is es) : ds = es := by
  induction h generalizing es with
  | nil => cases k; rfl
  | cons head _ _ ih =>
    cases k with
    | cons other _ tail =>
      obtain rfl := Option.some.inj (head.symm.trans other)
      rw [ih tail]

theorem lookup_unique {c i u v} (h : Lookup c i u) (k : Lookup c i v) : u = v := by
  cases h <;> cases k <;> rename_i hit <;> first
  | rfl
  | simp_all

theorem exports_unique {c es ts us} (h : Exported c es ts) (k : Exported c es us) :
    ts = us := by
  induction h generalizing us with
  | nil => cases k; rfl
  | cons head _ ih =>
    cases k with
    | cons other tail => rw [lookup_unique head other,ih tail]


def expectedDefs := imports.map (roll ∘ Prod.snd)

def expectedExports : List (String × Extern) :=
  [("memory",.mem 1),("BUMP_PTR",.global),("tool__tool_main",.func (roll entryType))]

def interface : Interface := ⟨expectedDefs.map Extern.func,expectedExports⟩

theorem import_step {types : List Signature} {m f i t is ds}
    (h : types[i]? = some t) (tail : Imported types is ds) :
    Imported types ((m,f,i)::is) (roll t::ds) := by
  have p := Imported.cons (m := m) (f := f) (i := i)
    (by rw [List.getElem?_map,h]; rfl) (roll_ok t) tail
  rwa [close_eq] at p

theorem pilot_imports : Imported pilot.types pilot.imports expectedDefs := by
  iterate 8 refine import_step rfl ?_
  exact .nil

theorem pilot_exports :
    Exported (contextAt pilot expectedDefs .exported) pilot.exports expectedExports :=
  .cons (.mem rfl) (.cons (.global rfl) (.cons (.func rfl) .nil))

theorem pilot_interface {b m} (h : Judged pilot b m) : m = interface := by
  obtain ⟨ds,ts,p,rfl⟩ := h
  obtain rfl := imports_unique p.bindings.imported pilot_imports
  obtain rfl := exports_unique p.exports pilot_exports
  exact closure_eq _

/-- Every accepted parse admits exactly the closed ordered interface.
    The result assigns types. It does not confer import authority. -/
theorem checked_module {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    {d b} (p : Module d b inner.data.toList) :
    ∀ m, Judged d b m ↔ m = interface := by
  obtain ⟨original,ok,_⟩ := checked_derivation h
  obtain ⟨rfl,rfl⟩ := module_unique p original
  obtain ⟨m,hm⟩ := reconstruct ok
  obtain rfl := pilot_interface hm
  intro m'
  exact ⟨pilot_interface,fun eq => eq.symm ▸ hm⟩

end Functional.Wasm.Spec.Linking
