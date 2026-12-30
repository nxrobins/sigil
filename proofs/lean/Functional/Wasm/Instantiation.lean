import Functional.Wasm.Schedule
import Functional.Wasm.Linking

/- Logical Wasm store for the numeric, one-module profile. Store addresses
   and module indices are distinct. No tags, passive data, references in
   signatures, imported memories, shared state, GC or start function. -/
namespace Functional.Wasm.Spec.Instantiation
open Linking

structure Instance where
  types : List Definition
  funcs : List Nat
  globals : List Nat
  mems : List Nat
  tables : List Nat
  elems : List Nat
  exports : List Export

inductive Impl where
  | host (mod name : String)
  | guest (owner : Instance) (index : Nat) (code : Body)

structure Func where
  type : Definition
  impl : Impl

structure Mem where
  bytes : Nat
  read : Memory

structure Table where
  maximum : Nat
  slots : List (Option Nat)

structure Store where
  funcs : List Func
  globals : List Nat
  mems : List Mem
  tables : List Table
  elems : List (List Nat)

def boot : Store :=
  ⟨imports.map (fun (name,t) => ⟨roll t,.host "sigil" name⟩),[],[],[],[]⟩

def supplied (s : Store) (linked : List Nat) : Option (List Extern) :=
  linked.mapM fun a => do return .func (← s.funcs[a]?).type

def linked : List Nat := List.range imports.length

theorem externaddr_ok : supplied boot linked = some interface.inputs := by rfl

def fresh (pages : Nat) : Mem :=
  let size := pages * pageBytes
  ⟨size,fun i => if i < size then some fillByte else none⟩

theorem zeroed (pages i : Nat) : (fresh pages).bytes = pages * 65536 ∧
    (fresh pages).read i = if i < pages * 65536 then some 0 else none := by
  have width : pageBytes = 65536 := by decide
  simp [fresh,width,fillByte]

def addresses (m : Instance) : Space → List Nat
  | .funcs => m.funcs
  | .globals => m.globals
  | .mems => m.mems
  | .tables => m.tables
  | .elems => m.elems
  | _ => []

def remap (m : Instance) : External → Option External
  | .func x => ((addresses m funcAddress)[x]?).map External.func
  | .global x => ((addresses m globalAddress)[x]?).map External.global
  | .mem x => ((addresses m memAddress)[x]?).map External.mem

theorem remapped (m : Instance) (i : Nat) :
    remap m (.func i) = m.funcs[i]?.map External.func ∧
    remap m (.mem i) = m.mems[i]?.map External.mem ∧
    remap m (.global i) = m.globals[i]?.map External.global := by
  exact ⟨rfl,rfl,rfl⟩

/-- The one global initializer is a constant. Its temporary cell is added
    before ref.null and the ref.func expressions run. The latter see the
    predicted fresh function address before the guest code is installed. -/
def allocateStore (s : Store) (links : List Nat) (d : Shape) (fn : Body) :
    Option (Store × Instance) := do
  let types := d.types.map (close ∘ roll)
  let newAddrs := [s.funcs.length]
  let early := evalFuncs links newAddrs
  let temps := s.globals ++ [d.initial]
  let refs ← d.functions.mapM fun x => early[x]?
  let gs := if keepGlobals then temps else s.globals
  let provisional : Instance :=
    ⟨types,exportFuncs links newAddrs,[gs.length],[s.mems.length],
      [s.tables.length],[s.elems.length],[]⟩
  let es ← d.exports.mapM fun (nm,x) => do return (nm,← remap provisional x)
  let m := {provisional with funcs := moduleFuncs links newAddrs, exports := es}
  let dt ← types[d.functionType]?
  let f : Func := ⟨dt,.guest m d.functionType fn⟩
  let table : Table := ⟨d.maximum,List.replicate d.minimum none⟩
  return (⟨s.funcs ++ [f], gs ++ [d.initial], s.mems ++ [fresh d.pages],
    s.tables ++ [table], s.elems ++ [refs]⟩,m)

def owner : Instance :=
  ⟨pilot.types.map roll,[0,1,2,3,4,5,6,7,8],[1],[0],[0],[0],
    [("memory",.mem 0),("BUMP_PTR",.global 1),("tool__tool_main",.func 8)]⟩

def installed (fn : Body) : Store :=
  ⟨boot.funcs ++ [⟨roll entryType,.guest owner 8 fn⟩],
    [1024,1024],[fresh 1],[⟨1,[none]⟩],[[8]]⟩

theorem installed_ok (fn : Body) :
    allocateStore boot linked pilot fn = some (installed fn,owner) := by rfl

theorem installed_code (fn : Body) :
    (installed fn).funcs[8]? = some ⟨roll entryType,.guest owner 8 fn⟩ ∧
    supplied (installed fn) linked = some interface.inputs := by
  exact ⟨rfl,rfl⟩

/-- Each positive case consumes one element, sets exactly one slot and
    repeats. Bounds precede even the zero-length case. None includes TRAP. -/
def transfer (refs : List Nat) (i j : Nat) (slots : List (Option Nat)) :
    Nat → Option (List (Option Nat))
  | 0 => if exceeds i j 0 slots.length refs.length then none else some slots
  | n+1 => do
    if exceeds i j (n+1) slots.length refs.length then none else
      let r ← refs[j]?
      guard (i < slots.length)
      transfer refs (advanceTable i) (advanceElem j) (slots.set i (some r)) n

def runOps (m : Instance) (s : Store) (stack : List Nat) : List Op → Option Store
  | [] => if stack.isEmpty then some s else none
  | .push v :: more => runOps m s (v :: stack) more
  | .init t e :: more => do
    let n::j::i::rest := stack | none
    let a ← m.tables[t]?
    let table ← s.tables[a]?
    let b ← m.elems[e]?
    let refs ← s.elems[b]?
    let slots ← transfer refs i j table.slots n
    runOps m {s with tables := s.tables.set a {table with slots}} rest more
  | .drop e :: more => do
    let b ← m.elems[e]?
    guard (b < s.elems.length)
    runOps m {s with elems := s.elems.set b []} stack more

def instantiate (d : Shape) (fn : Body) : Option (Store × Instance) := do
  let (s,m) ← allocateStore boot linked d fn
  let s' ← runOps m s [] (segment 0 d.table d.offset d.functions.length)
  return (s',m)

def ready (fn : Body) : Store :=
  {installed fn with tables := [⟨1,[some 8]⟩],elems := [[]]}

theorem active_ops (x y offset n : Nat) :
    segment x y offset n = [.push offset,.push 0,.push n,.init y x,.drop x] := by rfl

theorem initialized (fn : Body) :
    instantiate pilot fn = some (ready fn,owner) := by
  unfold instantiate
  rw [installed_ok,active_ops]
  rfl

theorem lookup_ready (fn : Body) :
    (ready fn).funcs[8]? = some ⟨roll entryType,.guest owner 8 fn⟩ ∧
    supplied (ready fn) linked = some interface.inputs := installed_code fn

structure Frame where
  context : Instance
  frameArity : Nat
  labelArity : Nat
  state : Redex

def kindOf : Value → Kind
  | .i32 _ => .i32
  | .i64 _ => .i64

def initialValue : Kind → Value
  | .i32 => .i32 (BitVec.ofNat 32 Validation.defaultInt)
  | .i64 => .i64 (BitVec.ofNat 64 Validation.defaultInt)

/-- Only guest entry is supported. Invocation supplies a typed function
    reference to CALL_REF. The empty exit continuation of the outer label
    and the function frame are implicit in the focused machine. -/
def callGuest (s : Store) (address : Nat) (args : Stack) (b : Nat) : Option Frame := do
  let f ← s.funcs[address]?
  let t ← expand f.type
  guard (args.map kindOf = t.args)
  let .guest m _ fn := f.impl | none
  let (n,k) := arities t.args.length t.results.length
  let locals := makeLocals args (fn.locals.map initialValue)
  return ⟨m,n,k,⟨.region fn.code [] locals [],b,[]⟩⟩

theorem frame_order (args defaults : Stack) (n m : Nat) :
    makeLocals args defaults = args ++ defaults ∧ arities n m = (m,m) := by
  exact ⟨rfl,rfl⟩

theorem initial_zero : initialValue = zero := by
  funext k
  cases k <;> rfl

theorem call_entry {s : Store} {fn : Body}
    (h : s.funcs[8]? = some ⟨roll entryType,.guest owner 8 fn⟩)
    (xs : Array UInt8) (b : Nat) :
    callGuest s 8 [.i64 (Pilot.word base),.i64 (Pilot.word xs.size)] b =
      some ⟨owner,1,1,embed (start fn xs b)⟩ := by
  have order := frame_order [.i64 (Pilot.word base),.i64 (Pilot.word xs.size)]
    (fn.locals.map zero) 2 1
  simp [callGuest,h,expand_roll,guard,entryType,kindOf,initial_zero,order.1,order.2]
  rfl


/-- The embedding writes only to memory and to the exported global. -/
def write (mem : Mem) (offset : Nat) (xs : Array UInt8) : Mem :=
  ⟨mem.bytes,fun i =>
    if i < mem.bytes ∧ offset ≤ i ∧ i < offset + xs.size then xs[i-offset]? else mem.read i⟩

theorem placed_fresh (xs : Array UInt8) :
    write (fresh 1) base xs = ⟨65536,placed xs⟩ := by
  apply congrArg (Mem.mk 65536)
  funext i
  change (if i < 65536 ∧ 1024 ≤ i ∧ i < 1024 + xs.size then xs[i-1024]?
    else (fresh 1).read i) = placed xs i
  rw [(zeroed 1 i).2]
  unfold placed
  simp only [Nat.one_mul]
  repeat' split
  all_goals first | rfl | omega

theorem input_written (xs : Array UInt8) (hx : xs.size ≤ 4096) (i : Nat)
    (hi : i < xs.size) : placed xs (base+i) = some xs[i] := by
  unfold placed base
  simp [show 1024+i < 65536 by omega,hi]

theorem outside (xs : Array UInt8) (i : Nat) (h : i < base ∨ base + xs.size ≤ i) :
    placed xs i = (fresh 1).read i := by
  rw [(zeroed 1 i).2]
  unfold base at h
  simp [placed,show ¬ (1024 ≤ i ∧ i < 1024 + xs.size) by omega]

def staged (fn : Body) (xs : Array UInt8) : Store :=
  {ready fn with globals := [1024,base+xs.size],mems := [⟨65536,placed xs⟩]}

def stage (s : Store) (ma ga : Nat) (xs : Array UInt8) : Option (Store × Stack) := do
  let mem ← s.mems[ma]?
  let bump ← s.globals[ga]?
  guard (xs.size ≤ 4096 ∧ bump + xs.size ≤ mem.bytes ∧ bump + xs.size < 2^32)
  let s' := {s with
    mems := s.mems.set ma (write mem bump xs)
    globals := s.globals.set ga (bump+xs.size)}
  return (s',[.i64 (Pilot.word bump),.i64 (Pilot.word xs.size)])

theorem stage_ok (fn : Body) (xs : Array UInt8) (hx : xs.size ≤ 4096) :
    stage (ready fn) 0 1 xs =
      some (staged fn xs,[.i64 (Pilot.word base),.i64 (Pilot.word xs.size)]) := by
  have mem : (ready fn).mems[0]? = some (fresh 1) := rfl
  have cell : (ready fn).globals[1]? = some base := rfl
  have size : (fresh 1).bytes = 65536 := rfl
  have ok : base+xs.size ≤ 65536 ∧ base+xs.size < 2^32 := by unfold base; omega
  simp [stage,mem,cell,size,hx,ok.1,ok.2,guard,placed_fresh]
  rfl

theorem staged_entry (fn : Body) (xs : Array UInt8) (b : Nat) :
    callGuest (staged fn xs) 8 [.i64 (Pilot.word base),.i64 (Pilot.word xs.size)] b =
      some ⟨owner,1,1,embed (start fn xs b)⟩ :=
  call_entry (lookup_ready fn).1 xs b

end Functional.Wasm.Spec.Instantiation
